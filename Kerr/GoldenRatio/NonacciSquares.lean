/-
Copyright 2026 James C. Kerr (QuantQJ). Licensed under the Apache License, Version 2.0.

The definitions `nonacci`, `a`, the statement `known_prime_and_semiprimes` and the proposition
`ConjectureStatement` are copied from google-deepmind/formal-conjectures,
`FormalConjectures/OEIS/107247.lean` (namespace `OeisA107247`),
Copyright 2026 The Formal Conjectures Authors, Apache-2.0
(https://github.com/google-deepmind/formal-conjectures). There `conjecture.answer` is a `sorry`;
here it is a parameter of `ConjectureStatement`.
-/
import Mathlib

/-!
# Sums of squares of nonacci numbers (OEIS A107247)

`a n = ∑_{k < n+2} nonacci k ^ 2`, where `nonacci` is the Fibonacci 9-step sequence.
formal-conjectures asks for the next prime in this sequence after `a 8 = 2`.

Proved here:
* `two_dvd_a` / `a_odd`: `a n` is odd exactly when `n ≡ 7 (mod 10)`; hence
  `not_prime_of_mod_ne_seven`: for `n > 8`, `n ≢ 7 (mod 10)`, `a n` is not prime.
* `not_prime_of_le`: `a n` is not prime for `8 < n ≤ 1507` (kernel-checked Fermat base-3
  witnesses for `n ≡ 7 (mod 10)`; binary exponentiation `powMod` proved correct).
* `prime_index_facts`, `lt_sInf`: every `n > 8` with `a n` prime satisfies `n ≡ 7 (mod 10)` and
  `n > 1507`.
* `known_prime_and_semiprimes`: the formal-conjectures statement, proved.

Not proved: whether a further prime exists, i.e. the value in `ConjectureStatement`.
-/

namespace Kerr.NonacciSquares

/-- Nonacci number (Fibonacci 9-step number), copied from formal-conjectures. -/
def nonacci : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0
  | 8 => 1
  | n + 9 =>
    nonacci (n + 8) + nonacci (n + 7) + nonacci (n + 6) + nonacci (n + 5) +
    nonacci (n + 4) + nonacci (n + 3) + nonacci (n + 2) + nonacci (n + 1) + nonacci n

/-- Sum of squares of nonacci numbers, copied from formal-conjectures (`OeisA107247.a`). -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 2), (nonacci k) ^ 2

theorem nonacci_add_nine (n : ℕ) : nonacci (n + 9) =
    nonacci (n + 8) + nonacci (n + 7) + nonacci (n + 6) + nonacci (n + 5) +
    nonacci (n + 4) + nonacci (n + 3) + nonacci (n + 2) + nonacci (n + 1) + nonacci n := by
  rw [nonacci]

/-- State of the iteration at index `k`: nine consecutive nonacci values and the
sum of squares up to index `k + 8`. -/
structure St where
  f0 : ℕ
  f1 : ℕ
  f2 : ℕ
  f3 : ℕ
  f4 : ℕ
  f5 : ℕ
  f6 : ℕ
  f7 : ℕ
  f8 : ℕ
  s : ℕ

def St.next (t : St) : St :=
  let x := t.f0 + t.f1 + t.f2 + t.f3 + t.f4 + t.f5 + t.f6 + t.f7 + t.f8
  ⟨t.f1, t.f2, t.f3, t.f4, t.f5, t.f6, t.f7, t.f8, x, t.s + x * x⟩

def St.init : St := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 1⟩

def iter : ℕ → St
  | 0 => St.init
  | k + 1 => (iter k).next

theorem iter_eq (k : ℕ) : iter k =
    ⟨nonacci k, nonacci (k + 1), nonacci (k + 2), nonacci (k + 3), nonacci (k + 4),
      nonacci (k + 5), nonacci (k + 6), nonacci (k + 7), nonacci (k + 8),
      ∑ j ∈ Finset.range (k + 9), nonacci j ^ 2⟩ := by
  induction k with
  | zero => simp [iter, St.init, Finset.sum_range_succ, nonacci]
  | succ k ih =>
    rw [iter, ih, St.next]
    simp only [St.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · rw [show k + 1 + 8 = k + 9 by ring, nonacci_add_nine]; ring
    · rw [show k + 1 + 9 = (k + 9) + 1 by ring,
        Finset.sum_range_succ (fun j => nonacci j ^ 2) (k + 9), nonacci_add_nine]; ring

theorem a_eq_iter (n : ℕ) (hn : 7 ≤ n) : a n = (iter (n - 7)).s := by
  rw [iter_eq, a]; dsimp only; rw [show n - 7 + 9 = n + 2 by omega]

/-- Binary modular exponentiation with fuel. -/
def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | f + 1, b, e, acc =>
    if e = 0 then acc % m
    else powModAux m f (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

theorem powModAux_eq (m : ℕ) : ∀ (f b e acc : ℕ), e ≤ f →
    powModAux m f b e acc = acc * b ^ e % m := by
  intro f
  induction f with
  | zero => intro b e acc he; simp [powModAux, Nat.le_zero.mp he]
  | succ f ih =>
    intro b e acc he
    rw [powModAux]
    split_ifs with h0 h1
    · simp [h0]
    · rw [ih _ _ _ (by omega)]
      obtain ⟨q, rfl⟩ : ∃ q, e = 2 * q + 1 := ⟨e / 2, by omega⟩
      rw [show (2 * q + 1) / 2 = q by omega]
      have h1 : acc * b % m * (b * b % m) ^ q ≡ acc * b * (b * b) ^ q [MOD m] :=
        (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow q)
      have h2 : acc * b * (b * b) ^ q = acc * b ^ (2 * q + 1) := by ring
      rw [h2] at h1; exact h1
    · rw [ih _ _ _ (by omega)]
      obtain ⟨q, rfl⟩ : ∃ q, e = 2 * q := ⟨e / 2, by omega⟩
      rw [show (2 * q) / 2 = q by omega]
      have h1 : acc * (b * b % m) ^ q ≡ acc * (b * b) ^ q [MOD m] :=
        (Nat.ModEq.refl acc).mul ((Nat.mod_modEq _ _).pow q)
      have h2 : acc * (b * b) ^ q = acc * b ^ (2 * q) := by ring
      rw [h2] at h1; exact h1

def powMod (b e m : ℕ) : ℕ := powModAux m e b e 1

theorem powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  rw [powMod, powModAux_eq m e b e 1 le_rfl, one_mul]

/-- Fermat base-3 compositeness test. -/
def fermat3Composite (x : ℕ) : Bool := 3 < x && powMod 3 (x - 1) x != 1

theorem not_prime_of_fermat3Composite {x : ℕ} (h : fermat3Composite x = true) : ¬ x.Prime := by
  intro hp
  simp only [fermat3Composite, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    powMod_eq] at h
  obtain ⟨h3, hne⟩ := h
  have hcop : Nat.Coprime 3 x := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
  apply hne
  rw [Nat.ModEq] at this
  rw [this, Nat.one_mod_eq_one.mpr (by omega)]

/-- Check, along the iteration, a Boolean predicate of `(k, iter k)` for `m` consecutive `k`. -/
def allFrom (P : ℕ → St → Bool) : ℕ → ℕ → St → Bool
  | 0, _, _ => true
  | m + 1, k, t => P k t && allFrom P m (k + 1) t.next

theorem allFrom_spec (P : ℕ → St → Bool) : ∀ m k, allFrom P m k (iter k) = true →
    ∀ j < m, P (k + j) (iter (k + j)) = true := by
  intro m
  induction m with
  | zero => intro k _ j hj; omega
  | succ m ih =>
    intro k h j hj
    simp only [allFrom, Bool.and_eq_true] at h
    rcases j with _ | j
    · simpa using h.1
    · have := ih (k + 1) (by simpa [iter] using h.2) j (by omega)
      rwa [show k + 1 + j = k + (j + 1) by ring] at this

/-- Check at iteration index `k` (sequence index `n = k + 7`): passes unless `k ≡ 0 (mod 10)`,
`k ≥ 10` and the Fermat base-3 test does not refute primality of `a (k + 7)`. -/
def candOK (k : ℕ) (t : St) : Bool := k % 10 != 0 || k < 10 || fermat3Composite t.s


theorem nonacci_add_ten (k : ℕ) : nonacci (k + 10) + nonacci k = 2 * nonacci (k + 9) := by
  have h1 : nonacci (k + 10) =
      nonacci (k + 9) + nonacci (k + 8) + nonacci (k + 7) + nonacci (k + 6) +
      nonacci (k + 5) + nonacci (k + 4) + nonacci (k + 3) + nonacci (k + 2) + nonacci (k + 1) :=
    nonacci_add_nine (k + 1)
  have h2 := nonacci_add_nine k
  omega

theorem sum_ten (m : ℕ) : ∑ i ∈ Finset.range 10, nonacci (m + i) = 2 * nonacci (m + 9) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have := nonacci_add_nine m
  simp only [add_zero]
  omega

theorem sq_mod_two (x : ℕ) : x ^ 2 % 2 = x % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [Nat.pow_mod, h]

theorem sum_ten_sq_mod_two (m : ℕ) : (∑ i ∈ Finset.range 10, nonacci (m + i) ^ 2) % 2 = 0 := by
  rw [Finset.sum_nat_mod]
  simp_rw [sq_mod_two]
  rw [← Finset.sum_nat_mod, sum_ten]
  simp

theorem a_add_ten_mod_two (n : ℕ) : a (n + 10) % 2 = a n % 2 := by
  rw [a, a, show n + 10 + 2 = (n + 2) + 10 by ring, Finset.sum_range_add, Nat.add_mod,
    sum_ten_sq_mod_two]
  simp

theorem a_mod_two (n : ℕ) : a n % 2 = if n % 10 = 7 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 10
    · interval_cases n <;> decide +kernel
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      rw [a_add_ten_mod_two, ih m (by omega), Nat.add_mod_right]

/-- `a n` is even unless `n ≡ 7 (mod 10)`. -/
theorem two_dvd_a {n : ℕ} (h : n % 10 ≠ 7) : 2 ∣ a n := by
  have := a_mod_two n
  simp only [h, ite_false] at this
  exact Nat.dvd_of_mod_eq_zero this

/-- `a n` is odd when `n ≡ 7 (mod 10)`. -/
theorem a_odd {n : ℕ} (h : n % 10 = 7) : a n % 2 = 1 := by
  simp [a_mod_two, h]

theorem a_le_succ (n : ℕ) : a n ≤ a (n + 1) := by
  rw [a, a, show n + 1 + 2 = (n + 2) + 1 by ring,
    Finset.sum_range_succ (fun k => nonacci k ^ 2) (n + 2)]
  exact Nat.le_add_right _ _

theorem a_mono : Monotone a := monotone_nat_of_le_succ a_le_succ

theorem a_eight : a 8 = 2 := by rw [a_eq_iter 8 (by norm_num)]; rfl
theorem a_nine : a 9 = 6 := by rw [a_eq_iter 9 (by norm_num)]; rfl
theorem a_ten : a 10 = 22 := by rw [a_eq_iter 10 (by norm_num)]; rfl
theorem a_eleven : a 11 = 86 := by rw [a_eq_iter 11 (by norm_num)]; rfl
theorem a_thirteen : a 13 = 1366 := by rw [a_eq_iter 13 (by norm_num)]; rfl
theorem a_fourteen : a 14 = 5462 := by rw [a_eq_iter 14 (by norm_num)]; rfl
theorem a_sixteen : a 16 = 87382 := by rw [a_eq_iter 16 (by norm_num)]; rfl
theorem a_seventeen : a 17 = 348503 := by rw [a_eq_iter 17 (by norm_num)]; rfl
theorem a_twentyseven : a 27 = 358201316657 := by rw [a_eq_iter 27 (by norm_num)]; rfl

theorem six_le_a {n : ℕ} (h : 9 ≤ n) : 6 ≤ a n := a_nine ▸ a_mono h

/-- For `n > 8` with `n ≢ 7 (mod 10)`, `a n` is even and at least `6`, hence not prime. -/
theorem not_prime_of_mod_ne_seven {n : ℕ} (h8 : 8 < n) (h : n % 10 ≠ 7) : ¬ (a n).Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 2 (two_dvd_a h) with h2 | h2
  · omega
  · have := six_le_a (show 9 ≤ n by omega); omega


/-! ### Kernel-checked compositeness for `8 < n ≤ 1507`

For `n ≢ 7 (mod 10)` compositeness is `not_prime_of_mod_ne_seven`. For `n ≡ 7 (mod 10)`,
`17 ≤ n ≤ 1507`, the kernel evaluates `3 ^ (a n - 1) mod a n` by binary exponentiation and finds it
`≠ 1`, which contradicts Fermat's little theorem if `a n` were prime. -/

theorem fermat_certificate : allFrom candOK 1501 0 St.init = true := by decide +kernel

theorem not_prime_of_le {n : ℕ} (h8 : 8 < n) (hn : n ≤ 1507) : ¬ (a n).Prime := by
  by_cases h7 : n % 10 = 7
  · have hk := allFrom_spec candOK 1501 0 fermat_certificate (n - 7) (by omega)
    rw [zero_add] at hk
    simp only [candOK, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hk
    rw [a_eq_iter n (by omega)]
    rcases hk with (hk | hk) | hk
    · omega
    · omega
    · exact not_prime_of_fermat3Composite hk
  · exact not_prime_of_mod_ne_seven h8 h7

theorem prime_index_facts {n : ℕ} (h : n ∈ {n : ℕ | 8 < n ∧ (a n).Prime}) :
    n % 10 = 7 ∧ 1507 < n := by
  obtain ⟨h8, hp⟩ := h
  refine ⟨?_, ?_⟩
  · by_contra h7; exact not_prime_of_mod_ne_seven h8 h7 hp
  · by_contra hle; exact not_prime_of_le h8 (by omega) hp

theorem lt_sInf (hne : {n : ℕ | 8 < n ∧ (a n).Prime}.Nonempty) :
    1507 < sInf {n : ℕ | 8 < n ∧ (a n).Prime} :=
  (prime_index_facts (Nat.sInf_mem hne)).2

set_option maxRecDepth 100000 in
theorem prime_5045088967 : Nat.Prime 5045088967 := by norm_num

/-- formal-conjectures `OeisA107247.known_prime_and_semiprimes`, proved. -/
theorem known_prime_and_semiprimes :
  (a 8).Prime ∧
  (a 9).IsSemiprime ∧
  (a 10).IsSemiprime ∧
  (a 11).IsSemiprime ∧
  (a 13).IsSemiprime ∧
  (a 14).IsSemiprime ∧
  (a 16).IsSemiprime ∧
  (a 17).IsSemiprime ∧
  (a 27).IsSemiprime := by
  rw [a_eight, a_nine, a_ten, a_eleven, a_thirteen, a_fourteen, a_sixteen, a_seventeen,
    a_twentyseven, show (6 : ℕ) = 2 * 3 by norm_num, show (22 : ℕ) = 2 * 11 by norm_num,
    show (86 : ℕ) = 2 * 43 by norm_num, show (1366 : ℕ) = 2 * 683 by norm_num,
    show (5462 : ℕ) = 2 * 2731 by norm_num, show (87382 : ℕ) = 2 * 43691 by norm_num,
    show (348503 : ℕ) = 37 * 9419 by norm_num,
    show (358201316657 : ℕ) = 71 * 5045088967 by norm_num]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Nat.Prime.mul_isAlmostPrime_two (by norm_num) prime_5045088967⟩ <;>
    exact Nat.Prime.mul_isAlmostPrime_two (by norm_num) (by norm_num)

/-- formal-conjectures `OeisA107247.conjecture`, with `conjecture.answer` as the parameter
`answer`: the next prime of the sequence after `a 8 = 2`. Open; not proved here. -/
def ConjectureStatement (answer : ℕ) : Prop :=
  answer = a (sInf {n : ℕ | 8 < n ∧ (a n).Prime})

end Kerr.NonacciSquares
