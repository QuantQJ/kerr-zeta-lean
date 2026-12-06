import Mathlib

/-!
# Determinants of the Fibonacci-sum matrix (MathOverflow 513340)

`M_n` is the `n × n` matrix with `(M_n)_{ij} = 1` iff `i + j` is a Fibonacci number
(`1 ≤ i, j ≤ n`).  MathOverflow question 513340 (Philip Weiss) asks for `det M_n ∈ {-1, 0, 1}`
(solved there: the accepted answer by Philip Weiss proves `M_n` totally unimodular; David
E Speyer's answer gives the outerplanar embedding of the Fibonacci-sum graph) and for a
characterization of the `n` with `det M_n ≠ 0`; Wolfgang's answer records self-similar
patterns in the Zeckendorf representations of these `n`.

This file proves an exact recursive rule for `det M_n`, sign included.

Write `q 0, q 1, q 2, … = 1, 2, 3, 5, 8, …` and, for a finite set `X` of indices, let
`A(m, X)` be the `m × m` matrix `[i + j = q t for some t ∉ X]`, so `M_n = A(n, ∅)`.
For `m = q (k+2) + d` with `0 ≤ d < q (k+1)` (Zeckendorf top index `k + 2`) and `X`
containing only indices `≥ k + 2`:

* if `k + 3 ∈ X` then `det A(m, X) = 0` (the row `q (k+2)` vanishes);
* if `k + 4 ∉ X` and `q (k+1) ≤ 2d` then
  `det A(m, X) = ± det A(d, X ∪ {k+1} ∪ ({k} if k + 2 ∉ X))`;
* otherwise `det A(m, X) = ± det A(q (k+1) - 1 - d, X ∪ ({k} if k + 2 ∉ X))`,

with the explicit signs of `fdetAux`.  The reduction removes the top block `(q (k+2), m]`
(pendant rows and "ears", i.e. 4-cycles with two adjacent degree-2 vertices) and then the
block `[q (k+1), q (k+2)]`, using only row/column operations; every removal is one of the
generic lemmas `det_pendant`, `det_ear`, `det_loop_ear`, `Bm_loop`, `det_isolated`.

Main results:
* `det_fibSumMatrix : (fibSumMatrix n).det = fibDet n`
* `det_fibSumMatrix_mem : det M_n ∈ {-1, 0, 1}`
* `det_fibSumMatrix_ne_zero_iff : det M_n ≠ 0 ↔ fibNZ n = true`
* `nonzero_upto_120` : the list `1, 2, 3, 5, 9, 14, …, 109` of the question.
-/

open Matrix Equiv

namespace Kerr.FibonacciSumDeterminant

/-- masked symmetric 0/1 matrix on labels `1..N` -/
def Bm (N : ℕ) (keep : ℕ → Bool) (E : ℕ → ℕ → Bool) : Matrix (Fin N) (Fin N) ℤ :=
  fun i j => if (keep (i.val + 1) && keep (j.val + 1)) = true then
    (if E (i.val + 1) (j.val + 1) = true then 1 else 0) else (if i = j then 1 else 0)

lemma Bm_congr {N : ℕ} {keep : ℕ → Bool} {E E' : ℕ → ℕ → Bool}
    (h : ∀ a b, keep a = true → keep b = true → E a b = E' a b) :
    Bm N keep E = Bm N keep E' := by
  ext i j
  unfold Bm
  by_cases hk : (keep (i.val + 1) && keep (j.val + 1)) = true
  · simp only [Bool.and_eq_true] at hk
    simp [hk.1, hk.2, h _ _ hk.1 hk.2]
  · simp [hk]

/-- the row of a kept index with prescribed neighbourhood -/
lemma Bm_row {N : ℕ} {keep : ℕ → Bool} {E : ℕ → ℕ → Bool} (T : Fin N)
    (kT : keep (T.val + 1) = true) (P : Fin N → Prop) [DecidablePred P]
    (hP : ∀ j : Fin N, P j → keep (j.val + 1) = true)
    (hnb : ∀ j : Fin N, keep (j.val + 1) = true → (E (T.val + 1) (j.val + 1) = true ↔ P j))
    (j : Fin N) :
    Bm N keep E T j = if P j then 1 else 0 := by
  unfold Bm
  by_cases kj : keep (j.val + 1) = true
  · simp only [kT, kj, Bool.and_self, ite_true]
    by_cases hj : P j
    · simp [hj, (hnb j kj).2 hj]
    · have : E (T.val + 1) (j.val + 1) = false := by
        cases h : E (T.val + 1) (j.val + 1)
        · rfl
        · exact absurd ((hnb j kj).1 h) hj
      simp [hj, this]
  · have hTj : T ≠ j := by rintro rfl; exact kj kT
    have hj : ¬ P j := fun h => kj (hP j h)
    simp [kT, kj, hTj, hj]


lemma Bm_col {N : ℕ} {keep : ℕ → Bool} {E : ℕ → ℕ → Bool} (hE : ∀ a b, E a b = E b a)
    (T : Fin N) (i : Fin N) : Bm N keep E i T = Bm N keep E T i := by
  unfold Bm
  rw [hE (i.val + 1), Bool.and_comm]
  by_cases h : i = T
  · subst h; rfl
  · simp only [h, Ne.symm h, ite_false]

/-- removing two indices from the mask -/
def rm2 (keep : ℕ → Bool) (a b : ℕ) : ℕ → Bool := fun x => keep x && x != a && x != b

lemma rm2_of_ne {N : ℕ} (keep : ℕ → Bool) (T S x : Fin N) (h1 : x ≠ T) (h2 : x ≠ S) :
    rm2 keep (T.val + 1) (S.val + 1) (x.val + 1) = keep (x.val + 1) := by
  have a1 : (x.val + 1 != T.val + 1) = true := by
    simp only [bne_iff_ne, ne_eq, Nat.add_right_cancel_iff]; exact fun h => h1 (Fin.ext h)
  have a2 : (x.val + 1 != S.val + 1) = true := by
    simp only [bne_iff_ne, ne_eq, Nat.add_right_cancel_iff]; exact fun h => h2 (Fin.ext h)
  simp [rm2, a1, a2]

lemma rm2_left {N : ℕ} (keep : ℕ → Bool) (T S : Fin N) :
    rm2 keep (T.val + 1) (S.val + 1) (T.val + 1) = false := by simp [rm2]

lemma rm2_right {N : ℕ} (keep : ℕ → Bool) (T S : Fin N) :
    rm2 keep (T.val + 1) (S.val + 1) (S.val + 1) = false := by simp [rm2]

/-- an index outside the mask has a unit row -/
lemma Bm_unkept {N : ℕ} {keep : ℕ → Bool} {E : ℕ → ℕ → Bool} (i j : Fin N)
    (h : keep (i.val + 1) = false) : Bm N keep E i j = if i = j then 1 else 0 := by
  unfold Bm; simp [h]

lemma Bm_unkept' {N : ℕ} {keep : ℕ → Bool} {E : ℕ → ℕ → Bool} (i j : Fin N)
    (h : keep (j.val + 1) = false) : Bm N keep E i j = if i = j then 1 else 0 := by
  unfold Bm; simp [h]

lemma Bm_kept {N : ℕ} {keep : ℕ → Bool} {E : ℕ → ℕ → Bool} (i j : Fin N)
    (hi : keep (i.val + 1) = true) (hj : keep (j.val + 1) = true) :
    Bm N keep E i j = if E (i.val + 1) (j.val + 1) = true then 1 else 0 := by
  unfold Bm; simp [hi, hj]

lemma Bm_same {N : ℕ} {keep keep' : ℕ → Bool} {E : ℕ → ℕ → Bool} (i j : Fin N)
    (hi : keep' (i.val + 1) = keep (i.val + 1)) (hj : keep' (j.val + 1) = keep (j.val + 1)) :
    Bm N keep' E i j = Bm N keep E i j := by
  unfold Bm; rw [hi, hj]

/-- pendant pair: row `T` has the single entry at `S` -/
theorem det_pendant {N : ℕ} {keep : ℕ → Bool} {E : ℕ → ℕ → Bool} (hE : ∀ a b, E a b = E b a)
    (T S : Fin N) (hTS : T ≠ S) (kT : keep (T.val + 1) = true) (kS : keep (S.val + 1) = true)
    (hnb : ∀ j : Fin N, keep (j.val + 1) = true → (E (T.val + 1) (j.val + 1) = true ↔ j = S)) :
    (Bm N keep E).det = - (Bm N (rm2 keep (T.val + 1) (S.val + 1)) E).det := by
  have hST : S ≠ T := fun h => hTS h.symm
  have rowT : ∀ j, Bm N keep E T j = if j = S then 1 else 0 :=
    Bm_row T kT (· = S) (by rintro j rfl; exact kS) hnb
  have colT : ∀ i, Bm N keep E i T = if i = S then 1 else 0 := fun i => by
    rw [Bm_col hE]; exact rowT i
  have h1 : (Bm N keep E).det = (Matrix.of fun i j => if i = T then Bm N keep E i j else
      Bm N keep E i j - Bm N keep E i S * Bm N keep E T j).det := by
    apply det_eq_of_forall_row_eq_smul_add_const
      (fun i => if i = T then 0 else Bm N keep E i S) T (by simp)
    intro i j
    by_cases hi : i = T
    · simp only [of_apply, hi, ite_true, zero_mul, add_zero]
    · simp only [of_apply, hi, ite_false, ite_true]; ring
  have h2 : (Matrix.of fun i j => if i = T then Bm N keep E i j else
      Bm N keep E i j - Bm N keep E i S * Bm N keep E T j).det =
      (Matrix.of fun i j : Fin N => if j = T then (if i = S then (1 : ℤ) else 0) else
        if i = S then 0 else if i = T then (if j = S then 1 else 0) else
        if j = S then 0 else Bm N keep E i j).det := by
    rw [← det_transpose, ← det_transpose (Matrix.of _)]
    apply det_eq_of_forall_row_eq_smul_add_const
      (fun j => if j = T then 0 else (if j = S then 0 else Bm N keep E S j)) T (by simp)
    intro i j
    simp only [transpose_apply, of_apply, rowT, colT]
    by_cases hiT : i = T
    · subst hiT; by_cases hjS : j = S
      · subst hjS; simp [hTS, hST, rowT, colT, hST, hTS]
      · by_cases hjT : j = i
        · subst hjT; simp [hTS, hST, rowT, colT, hTS]
        · simp [hTS, hST, rowT, colT, hjS, hjT, hTS]
    · by_cases hiS : i = S
      · subst hiS; by_cases hjT : j = T
        · subst hjT; simp [hTS, hST, rowT, colT, hTS, hST]
        · by_cases hjS : j = i
          · subst hjS; simp [hTS, hST, rowT, colT, hjT, hST]
          · simp [hTS, hST, rowT, colT, hjT, hjS, hST]
      · by_cases hjT : j = T
        · subst hjT; simp [hTS, hST, rowT, colT, hiT, hiS, hST, colT]
        · by_cases hjS : j = S
          · subst hjS; simp [hTS, hST, rowT, colT, hiT, hiS, hjT, hST]
          · simp [hTS, hST, rowT, colT, hiT, hiS, hjT, hjS]
  have h3 : (Matrix.of fun i j : Fin N => if j = T then (if i = S then (1 : ℤ) else 0) else
        if i = S then 0 else if i = T then (if j = S then 1 else 0) else
        if j = S then 0 else Bm N keep E i j) =
      (Bm N (rm2 keep (T.val + 1) (S.val + 1)) E).submatrix (swap T S) id := by
    ext i j
    simp only [of_apply, submatrix_apply, id]
    by_cases hiT : i = T
    · subst hiT
      rw [swap_apply_left, Bm_unkept _ _ (rm2_right keep i S)]
      by_cases hjT : j = i
      · subst hjT; simp [hTS, hST, hTS]
      · simp [hTS, hST, hjT, eq_comm]
    · by_cases hiS : i = S
      · subst hiS
        rw [swap_apply_right, Bm_unkept _ _ (rm2_left keep T i)]
        by_cases hjT : j = T
        · subst hjT; simp
        · simp [hTS, hST, hjT, Ne.symm hjT]
      · rw [swap_apply_of_ne_of_ne hiT hiS]
        by_cases hjT : j = T
        · subst hjT
          rw [Bm_unkept' _ _ (rm2_left keep j S)]; simp [hTS, hST, hiS, hiT]
        · by_cases hjS : j = S
          · subst hjS
            rw [Bm_unkept' _ _ (rm2_right keep T j)]; simp [hTS, hST, hiS, hiT, hjT]
          · simp only [hjT, hiS, hiT, hjS, ite_false]
            exact (Bm_same i j (rm2_of_ne keep T S i hiT hiS) (rm2_of_ne keep T S j hjT hjS)).symm
  rw [h1, h2, h3, det_permute, Perm.sign_swap hTS]
  simp

/-- removing one index from the mask -/
def rm1 (keep : ℕ → Bool) (a : ℕ) : ℕ → Bool := fun x => keep x && x != a

/-- deleting the (symmetric) edge `{a, b}` -/
def delE (E : ℕ → ℕ → Bool) (a b : ℕ) : ℕ → ℕ → Bool :=
  fun x y => E x y && !((x == a && y == b) || (x == b && y == a))

lemma delE_symm {E : ℕ → ℕ → Bool} (hE : ∀ a b, E a b = E b a) (a b : ℕ) :
    ∀ x y, delE E a b x y = delE E a b y x := by
  intro x y; unfold delE; rw [hE x y]; congr 2; rw [Bool.or_comm, Bool.and_comm, Bool.and_comm (x == a)]

lemma delE_of_ne {E : ℕ → ℕ → Bool} {a b x y : ℕ} (h : x ≠ a ∧ x ≠ b) :
    delE E a b x y = E x y := by
  unfold delE; simp [h.1, h.2]

lemma delE_of_ne' {E : ℕ → ℕ → Bool} {a b x y : ℕ} (h : y ≠ a ∧ y ≠ b) :
    delE E a b x y = E x y := by
  unfold delE; simp [h.1, h.2]

lemma delE_self {E : ℕ → ℕ → Bool} (a b : ℕ) : delE E a b a b = false := by
  unfold delE; simp

lemma delE_self' {E : ℕ → ℕ → Bool} (a b : ℕ) : delE E a b b a = false := by
  unfold delE; simp

lemma Fin_succ_ne {N : ℕ} {i j : Fin N} (h : i ≠ j) : i.val + 1 ≠ j.val + 1 := by
  intro h'; exact h (Fin.ext (by omega))

/-- a kept index without neighbours kills the determinant -/
theorem det_isolated {N : ℕ} {keep : ℕ → Bool} {E : ℕ → ℕ → Bool} (T : Fin N)
    (kT : keep (T.val + 1) = true)
    (hnb : ∀ j : Fin N, keep (j.val + 1) = true → E (T.val + 1) (j.val + 1) = false) :
    (Bm N keep E).det = 0 := by
  apply det_eq_zero_of_row_eq_zero T
  intro j
  by_cases kj : keep (j.val + 1) = true
  · rw [Bm_kept T j kT kj, hnb j kj]; simp
  · have hTj : T ≠ j := by rintro rfl; exact kj kT
    unfold Bm; simp [kj, hTj]

/-- an index whose only neighbour is itself can be dropped -/
theorem Bm_loop {N : ℕ} {keep : ℕ → Bool} {E : ℕ → ℕ → Bool} (hE : ∀ a b, E a b = E b a)
    (T : Fin N) (kT : keep (T.val + 1) = true)
    (hnb : ∀ j : Fin N, keep (j.val + 1) = true → (E (T.val + 1) (j.val + 1) = true ↔ j = T)) :
    Bm N keep E = Bm N (rm1 keep (T.val + 1)) E := by
  have rowT : ∀ j, Bm N keep E T j = if j = T then 1 else 0 :=
    Bm_row T kT (· = T) (by rintro j rfl; exact kT) hnb
  have r1 : rm1 keep (T.val + 1) (T.val + 1) = false := by simp [rm1]
  have r2 : ∀ x : Fin N, x ≠ T → rm1 keep (T.val + 1) (x.val + 1) = keep (x.val + 1) := by
    intro x hx; simp only [rm1]; have : x.val ≠ T.val := fun h => hx (Fin.ext h); simp [this]
  ext i j
  by_cases hiT : i = T
  · subst hiT; rw [rowT, Bm_unkept _ _ r1]; simp [eq_comm]
  · by_cases hjT : j = T
    · subst hjT; rw [Bm_col hE, rowT, Bm_unkept' _ _ r1]
    · exact (Bm_same i j (r2 i hiT) (r2 j hjT)).symm

/-- the two row/column operations behind an ear -/
theorem det_ear_ops {N : ℕ} {keep : ℕ → Bool} {E : ℕ → ℕ → Bool} (hE : ∀ a b, E a b = E b a)
    (T X : Fin N) (hTX : T ≠ X) (kT : keep (T.val + 1) = true) (kX : keep (X.val + 1) = true)
    (Q : Fin N → Prop) [DecidablePred Q] (hQ : ∀ j, Q j → keep (j.val + 1) = true) (hQT : ¬ Q T)
    (hQX : ¬ Q X)
    (hnb : ∀ j : Fin N, keep (j.val + 1) = true → (E (T.val + 1) (j.val + 1) = true ↔ Q j))
    (hXQ : ∀ j, Q j → E (X.val + 1) (j.val + 1) = true)
    (E' : ℕ → ℕ → Bool) (hE' : ∀ a b, E' a b = E' b a)
    (hE'1 : ∀ j : Fin N, Q j → E' (X.val + 1) (j.val + 1) = false)
    (hE'2 : ∀ i j : Fin N, i ≠ X → j ≠ X → E' (i.val + 1) (j.val + 1) = E (i.val + 1) (j.val + 1))
    (hE'3 : ∀ j : Fin N, ¬ Q j → E' (X.val + 1) (j.val + 1) = E (X.val + 1) (j.val + 1)) :
    (Bm N keep E).det = (Bm N keep E').det := by
  have rowT : ∀ j, Bm N keep E T j = if Q j then 1 else 0 := Bm_row T kT Q hQ hnb
  have colT : ∀ i, Bm N keep E i T = if Q i then 1 else 0 := fun i => by
    rw [Bm_col hE]; exact rowT i
  have hXT : X ≠ T := fun h => hTX h.symm
  have h1 : (Bm N keep E).det = (Matrix.of fun i j => if i = X then
      Bm N keep E X j - Bm N keep E T j else Bm N keep E i j).det := by
    apply det_eq_of_forall_row_eq_smul_add_const (fun i => if i = X then 1 else 0) T (by simp [hTX])
    intro i j
    by_cases hi : i = X
    · simp only [of_apply, hi, ite_true, hTX, ite_false, one_mul]; ring
    · simp only [of_apply, hi, ite_false, zero_mul, add_zero, hTX]
  have h2 : (Matrix.of fun i j => if i = X then
      Bm N keep E X j - Bm N keep E T j else Bm N keep E i j).det =
      (Matrix.of fun i j => if i = X then (if j = X then Bm N keep E X X else
        Bm N keep E X j - Bm N keep E T j) else
        (if j = X then Bm N keep E i X - Bm N keep E i T else Bm N keep E i j)).det := by
    rw [← det_transpose, ← det_transpose (Matrix.of _)]
    apply det_eq_of_forall_row_eq_smul_add_const (fun i => if i = X then 1 else 0) T (by simp [hTX])
    intro i j
    simp only [transpose_apply, of_apply]
    by_cases hi : i = X
    · subst hi
      by_cases hj : j = i
      · subst hj; simp [rowT, colT, hQX, hQT, hTX]
      · simp [hj, rowT, colT, hTX, hQT]
    · by_cases hj : j = X
      · subst hj; simp [hi, hTX, hXT]
      · simp [hi, hj, hTX]
  have h3 : (Matrix.of fun i j => if i = X then (if j = X then Bm N keep E X X else
        Bm N keep E X j - Bm N keep E T j) else
        (if j = X then Bm N keep E i X - Bm N keep E i T else Bm N keep E i j)) =
      Bm N keep E' := by
    ext i j
    simp only [of_apply]
    by_cases hi : i = X
    · rw [hi, ite_eq_left rfl]
      by_cases hj : j = X
      · rw [hj, ite_eq_left rfl]; unfold Bm; simp [kX, hE'3 X hQX]
      · rw [ite_eq_right hj, rowT]
        by_cases hq : Q j
        · have kj := hQ j hq
          rw [ite_eq_left hq, Bm_kept X j kX kj, Bm_kept (E := E') X j kX kj, hXQ j hq, hE'1 j hq]
          simp
        · rw [ite_eq_right hq, sub_zero]
          by_cases kj : keep (j.val + 1) = true
          · rw [Bm_kept X j kX kj, Bm_kept (E := E') X j kX kj, hE'3 j hq]
          · have kj' : keep (j.val + 1) = false := by simpa using kj
            rw [Bm_unkept' X j kj', Bm_unkept' X j kj']
    · rw [ite_eq_right hi]
      by_cases hj : j = X
      · rw [hj, ite_eq_left rfl, colT]
        by_cases hq : Q i
        · have ki := hQ i hq
          rw [ite_eq_left hq, Bm_kept i X ki kX, Bm_kept (E := E') i X ki kX, hE (i.val+1), hXQ i hq,
            hE' (i.val+1), hE'1 i hq]
          simp
        · rw [ite_eq_right hq, sub_zero]
          by_cases ki : keep (i.val + 1) = true
          · rw [Bm_kept i X ki kX, Bm_kept (E := E') i X ki kX, hE (i.val+1), hE' (i.val+1),
              hE'3 i hq]
          · have ki' : keep (i.val + 1) = false := by simpa using ki
            rw [Bm_unkept i X ki', Bm_unkept i X ki']
      · rw [ite_eq_right hj]; unfold Bm; rw [hE'2 i j hi hj]
  rw [h1, h2, h3]

lemma delE_eq {E : ℕ → ℕ → Bool} {a b x y : ℕ} (h : ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a))) :
    delE E a b x y = E x y := by
  unfold delE
  have h1 : (x == a && y == b) = false := by
    cases hx : (x == a) <;> cases hy : (y == b) <;> simp_all
  have h2 : (x == b && y == a) = false := by
    cases hx : (x == b) <;> cases hy : (y == a) <;> simp_all
  simp [h1, h2]

lemma delE_true {E : ℕ → ℕ → Bool} {a b x y : ℕ} :
    delE E a b x y = true ↔ E x y = true ∧ ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  unfold delE
  constructor
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      bne_iff_ne, beq_eq_false_iff_ne] at h
    refine ⟨h.1, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rcases h.2.1 with h' | h' <;> exact h' rfl
    · rcases h.2.2 with h' | h' <;> exact h' rfl
  · rintro ⟨h1, h2⟩
    rw [h1]
    have := delE_eq (E := E) h2
    unfold delE at this; rw [h1] at this; exact this

lemma rm2_comm (keep : ℕ → Bool) (a b : ℕ) : rm2 keep a b = rm2 keep b a := by
  funext x; simp only [rm2, Bool.and_assoc]; rw [Bool.and_comm (x != a)]

/-- ear removal: `T` has neighbours `U, Y`, `U` has neighbours `T, X`, and `X ~ Y`. -/
theorem det_ear {N : ℕ} {keep : ℕ → Bool} {E : ℕ → ℕ → Bool} (hE : ∀ a b, E a b = E b a)
    (T U X Y : Fin N) (hTU : T ≠ U) (hTX : T ≠ X) (hTY : T ≠ Y) (hUX : U ≠ X) (hUY : U ≠ Y)
    (hXY : X ≠ Y)
    (kT : keep (T.val + 1) = true) (kU : keep (U.val + 1) = true) (kX : keep (X.val + 1) = true)
    (kY : keep (Y.val + 1) = true)
    (hnbT : ∀ j : Fin N, keep (j.val + 1) = true → (E (T.val + 1) (j.val + 1) = true ↔ j = U ∨ j = Y))
    (hnbU : ∀ j : Fin N, keep (j.val + 1) = true → (E (U.val + 1) (j.val + 1) = true ↔ j = T ∨ j = X))
    (eXY : E (X.val + 1) (Y.val + 1) = true) :
    (Bm N keep E).det =
      - (Bm N (rm2 keep (T.val + 1) (U.val + 1)) (delE E (X.val + 1) (Y.val + 1))).det := by
  have sTU := Fin_succ_ne hTU; have sTX := Fin_succ_ne hTX; have sTY := Fin_succ_ne hTY
  have sUX := Fin_succ_ne hUX; have sUY := Fin_succ_ne hUY; have sXY := Fin_succ_ne hXY
  set E' := delE (delE E (X.val + 1) (Y.val + 1)) (X.val + 1) (U.val + 1) with hE'def
  have hE'sym : ∀ a b, E' a b = E' b a := delE_symm (delE_symm hE _ _) _ _
  have eXU : E (X.val + 1) (U.val + 1) = true := by
    rw [hE]; exact (hnbU X kX).2 (Or.inr rfl)
  have h1 := det_ear_ops hE T X hTX kT kX (fun j => j = U ∨ j = Y)
    (by rintro j (rfl | rfl) <;> assumption)
    (by rintro (h | h); exact hTU h; exact hTY h)
    (by rintro (h | h); exact hUX h.symm; exact hXY h)
    hnbT (by rintro j (rfl | rfl); exact eXU; exact eXY) E' hE'sym
    (by
      rintro j (rfl | rfl)
      · rw [hE'def]; unfold delE; simp
      · rw [hE'def, delE_eq (by omega)]; unfold delE; simp)
    (by
      intro i j hi hj
      have si := Fin_succ_ne hi; have sj := Fin_succ_ne hj
      rw [hE'def, delE_eq (by omega), delE_eq (by omega)])
    (by
      intro j hj
      have hjU : j ≠ U := fun h => hj (Or.inl h)
      have hjY : j ≠ Y := fun h => hj (Or.inr h)
      have sU := Fin_succ_ne hjU; have sY := Fin_succ_ne hjY
      rw [hE'def, delE_eq (by omega), delE_eq (by omega)])
  rw [h1]
  have h2 := det_pendant hE'sym U T (Ne.symm hTU) kU kT (by
    intro j kj
    by_cases hjX : j = X
    · subst hjX
      constructor
      · intro h; rw [hE'def, delE_true] at h; exact absurd (Or.inr ⟨rfl, rfl⟩) h.2
      · intro h; exact absurd h (Ne.symm hTX)
    · have sj := Fin_succ_ne hjX
      rw [hE'def, delE_eq (by omega), delE_eq (by omega), hnbU j kj]
      constructor
      · rintro (h | h); exact h; exact absurd h hjX
      · intro h; exact Or.inl h)
  rw [h2, rm2_comm]
  congr 2
  apply Bm_congr
  intro a b ha hb
  have haU : a ≠ U.val + 1 := by intro h; subst h; simp [rm2] at ha
  have hbU : b ≠ U.val + 1 := by intro h; subst h; simp [rm2] at hb
  rw [hE'def, delE_eq (by omega)]

/-- loop-ear removal: `T` has neighbours `T` (a loop) and `X`, and `X` has a loop. -/
theorem det_loop_ear {N : ℕ} {keep : ℕ → Bool} {E : ℕ → ℕ → Bool} (hE : ∀ a b, E a b = E b a)
    (T X : Fin N) (hTX : T ≠ X)
    (kT : keep (T.val + 1) = true) (kX : keep (X.val + 1) = true)
    (hnb : ∀ j : Fin N, keep (j.val + 1) = true → (E (T.val + 1) (j.val + 1) = true ↔ j = T ∨ j = X))
    (eXX : E (X.val + 1) (X.val + 1) = true) :
    (Bm N keep E).det = (Bm N (rm1 keep (T.val + 1)) (delE E (X.val + 1) (X.val + 1))).det := by
  have sTX := Fin_succ_ne hTX
  have hXT : X ≠ T := fun h => hTX h.symm
  set E' := delE (delE E (X.val + 1) (X.val + 1)) (X.val + 1) (T.val + 1) with hE'def
  have hE'sym : ∀ a b, E' a b = E' b a := delE_symm (delE_symm hE _ _) _ _
  have rowT : ∀ j, Bm N keep E T j = if (j = T ∨ j = X) then 1 else 0 :=
    Bm_row T kT (fun j => j = T ∨ j = X) (by rintro j (rfl | rfl) <;> assumption) hnb
  have colT : ∀ i, Bm N keep E i T = if (i = T ∨ i = X) then 1 else 0 := fun i => by
    rw [Bm_col hE]; exact rowT i
  have eXT : E (X.val + 1) (T.val + 1) = true := by rw [hE]; exact (hnb X kX).2 (Or.inr rfl)
  have mXX : Bm N keep E X X = 1 := by rw [Bm_kept X X kX kX, eXX]; simp
  have h1 : (Bm N keep E).det = (Matrix.of fun i j => if i = X then
      Bm N keep E X j - Bm N keep E T j else Bm N keep E i j).det := by
    apply det_eq_of_forall_row_eq_smul_add_const (fun i => if i = X then 1 else 0) T (by simp [hTX])
    intro i j
    by_cases hi : i = X
    · simp only [of_apply, hi, ite_true, hTX, ite_false, one_mul]; ring
    · simp only [of_apply, hi, ite_false, zero_mul, add_zero, hTX]
  have h2 : (Matrix.of fun i j => if i = X then
      Bm N keep E X j - Bm N keep E T j else Bm N keep E i j).det =
      (Matrix.of fun i j => if i = X then (if j = X then 0 else
        Bm N keep E X j - Bm N keep E T j) else
        (if j = X then Bm N keep E i X - Bm N keep E i T else Bm N keep E i j)).det := by
    rw [← det_transpose, ← det_transpose (Matrix.of _)]
    apply det_eq_of_forall_row_eq_smul_add_const (fun i => if i = X then 1 else 0) T (by simp [hTX])
    intro i j
    simp only [transpose_apply, of_apply]
    by_cases hi : i = X
    · rw [hi]
      by_cases hj : j = X
      · rw [hj]; simp [rowT, colT, hTX, hXT, mXX]
      · simp [hj, rowT, colT, hTX, hXT]
    · by_cases hj : j = X
      · rw [hj]; simp [hi, hTX, hXT]
      · simp [hi, hj, hTX]
  have h3 : (Matrix.of fun i j => if i = X then (if j = X then 0 else
        Bm N keep E X j - Bm N keep E T j) else
        (if j = X then Bm N keep E i X - Bm N keep E i T else Bm N keep E i j)) =
      Bm N keep E' := by
    ext i j
    simp only [of_apply]
    by_cases hi : i = X
    · rw [hi, ite_eq_left rfl]
      by_cases hj : j = X
      · rw [hj, ite_eq_left rfl, Bm_kept X X kX kX, hE'def]; unfold delE; simp
      · rw [ite_eq_right hj, rowT]
        by_cases hjT : j = T
        · rw [hjT, Bm_kept X T kX kT, Bm_kept (E := E') X T kX kT, eXT, hE'def]
          unfold delE; simp
        · have sj := Fin_succ_ne hj; have sjT := Fin_succ_ne hjT
          simp only [hjT, hj, or_self, ite_false, sub_zero]
          by_cases kj : keep (j.val + 1) = true
          · rw [Bm_kept X j kX kj, Bm_kept (E := E') X j kX kj, hE'def, delE_eq (by omega),
              delE_eq (by omega)]
          · have kj' : keep (j.val + 1) = false := by simpa using kj
            rw [Bm_unkept' X j kj', Bm_unkept' X j kj']
    · rw [ite_eq_right hi]
      by_cases hj : j = X
      · rw [hj, ite_eq_left rfl, colT]
        by_cases hiT : i = T
        · rw [hiT, Bm_kept T X kT kX, Bm_kept (E := E') T X kT kX, hE (T.val + 1), eXT, hE'def]
          unfold delE; simp
        · have si := Fin_succ_ne hi; have siT := Fin_succ_ne hiT
          simp only [hiT, hi, or_self, ite_false, sub_zero]
          by_cases ki : keep (i.val + 1) = true
          · rw [Bm_kept i X ki kX, Bm_kept (E := E') i X ki kX, hE'def, delE_eq (by omega),
              delE_eq (by omega)]
          · have ki' : keep (i.val + 1) = false := by simpa using ki
            rw [Bm_unkept i X ki', Bm_unkept i X ki']
      · rw [ite_eq_right hj]; unfold Bm
        have si := Fin_succ_ne hi; have sj := Fin_succ_ne hj
        rw [hE'def, delE_eq (by omega), delE_eq (by omega)]
  rw [h1, h2, h3]
  rw [Bm_loop hE'sym T kT (by
    intro j kj
    by_cases hjX : j = X
    · subst hjX
      constructor
      · intro h; rw [hE'def, delE_true] at h; exact absurd (Or.inr ⟨rfl, rfl⟩) h.2
      · intro h; exact absurd h.symm hTX
    · have sj := Fin_succ_ne hjX
      rw [hE'def, delE_eq (by omega), delE_eq (by omega), hnb j kj]
      constructor
      · rintro (h | h); exact h; exact absurd h hjX
      · intro h; exact Or.inl h)]
  congr 1
  apply Bm_congr
  intro a b ha hb
  have haT : a ≠ T.val + 1 := by intro h; subst h; simp [rm1] at ha
  have hbT : b ≠ T.val + 1 := by intro h; subst h; simp [rm1] at hb
  rw [hE'def, delE_eq (by omega)]

/-! ### Label versions (labels `1..N`) -/

/-- the index with label `a` -/
def lab {N : ℕ} (a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ N) : Fin N := ⟨a - 1, by omega⟩

lemma lab_val {N : ℕ} (a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ N) : (lab (N := N) a h1 h2).val + 1 = a := by
  simp [lab]; omega

lemma fin_eq_lab_iff {N : ℕ} (j : Fin N) (a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ N) :
    j = lab a h1 h2 ↔ j.val + 1 = a := by
  constructor
  · rintro rfl; exact lab_val a h1 h2
  · intro h; apply Fin.ext; simp [lab]; omega

theorem det_pendant_lab {N : ℕ} {keep : ℕ → Bool} {E : ℕ → ℕ → Bool} (hE : ∀ a b, E a b = E b a)
    (t s : ℕ) (ht1 : 1 ≤ t) (htN : t ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) (hts : t ≠ s)
    (kt : keep t = true) (ks : keep s = true)
    (hnb : ∀ a, 1 ≤ a → a ≤ N → keep a = true → (E t a = true ↔ a = s)) :
    (Bm N keep E).det = - (Bm N (rm2 keep t s) E).det := by
  have h := det_pendant hE (keep := keep) (E := E) (lab t ht1 htN) (lab s hs1 hsN)
    (by rw [Ne, fin_eq_lab_iff, lab_val]; exact hts)
    (by rw [lab_val]; exact kt) (by rw [lab_val]; exact ks)
    (by
      intro j kj
      rw [lab_val, fin_eq_lab_iff]
      exact hnb (j.val + 1) (by omega) (by omega) kj)
  rw [lab_val, lab_val] at h; exact h

theorem det_isolated_lab {N : ℕ} {keep : ℕ → Bool} {E : ℕ → ℕ → Bool}
    (t : ℕ) (ht1 : 1 ≤ t) (htN : t ≤ N) (kt : keep t = true)
    (hnb : ∀ a, 1 ≤ a → a ≤ N → keep a = true → E t a = false) :
    (Bm N keep E).det = 0 := by
  apply det_isolated (keep := keep) (E := E) (lab t ht1 htN) (by rw [lab_val]; exact kt)
  intro j kj
  rw [lab_val]
  exact hnb (j.val + 1) (by omega) (by omega) kj

theorem Bm_loop_lab {N : ℕ} {keep : ℕ → Bool} {E : ℕ → ℕ → Bool} (hE : ∀ a b, E a b = E b a)
    (t : ℕ) (ht1 : 1 ≤ t) (htN : t ≤ N) (kt : keep t = true)
    (hnb : ∀ a, 1 ≤ a → a ≤ N → keep a = true → (E t a = true ↔ a = t)) :
    Bm N keep E = Bm N (rm1 keep t) E := by
  have h := Bm_loop hE (keep := keep) (E := E) (lab t ht1 htN) (by rw [lab_val]; exact kt)
    (by
      intro j kj
      rw [lab_val, fin_eq_lab_iff]
      exact hnb (j.val + 1) (by omega) (by omega) kj)
  rw [lab_val] at h; exact h

theorem det_ear_lab {N : ℕ} {keep : ℕ → Bool} {E : ℕ → ℕ → Bool} (hE : ∀ a b, E a b = E b a)
    (t u x y : ℕ) (ht1 : 1 ≤ t) (htN : t ≤ N) (hu1 : 1 ≤ u) (huN : u ≤ N)
    (hx1 : 1 ≤ x) (hxN : x ≤ N) (hy1 : 1 ≤ y) (hyN : y ≤ N)
    (htu : t ≠ u) (htx : t ≠ x) (hty : t ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (kt : keep t = true) (ku : keep u = true) (kx : keep x = true) (ky : keep y = true)
    (hnbT : ∀ a, 1 ≤ a → a ≤ N → keep a = true → (E t a = true ↔ a = u ∨ a = y))
    (hnbU : ∀ a, 1 ≤ a → a ≤ N → keep a = true → (E u a = true ↔ a = t ∨ a = x))
    (exy : E x y = true) :
    (Bm N keep E).det = - (Bm N (rm2 keep t u) (delE E x y)).det := by
  have ne : ∀ a b (h1 : 1 ≤ a) (h2 : a ≤ N) (h3 : 1 ≤ b) (h4 : b ≤ N), a ≠ b →
      lab (N := N) a h1 h2 ≠ lab b h3 h4 := by
    intro a b h1 h2 h3 h4 hab; rw [Ne, fin_eq_lab_iff, lab_val]; exact hab
  have h := det_ear hE (keep := keep) (E := E) (lab t ht1 htN) (lab u hu1 huN) (lab x hx1 hxN) (lab y hy1 hyN)
    (ne _ _ _ _ _ _ htu) (ne _ _ _ _ _ _ htx) (ne _ _ _ _ _ _ hty) (ne _ _ _ _ _ _ hux)
    (ne _ _ _ _ _ _ huy) (ne _ _ _ _ _ _ hxy)
    (by rw [lab_val]; exact kt) (by rw [lab_val]; exact ku) (by rw [lab_val]; exact kx)
    (by rw [lab_val]; exact ky)
    (by
      intro j kj
      rw [lab_val, fin_eq_lab_iff, fin_eq_lab_iff]
      exact hnbT (j.val + 1) (by omega) (by omega) kj)
    (by
      intro j kj
      rw [lab_val, fin_eq_lab_iff, fin_eq_lab_iff]
      exact hnbU (j.val + 1) (by omega) (by omega) kj)
    (by rw [lab_val, lab_val]; exact exy)
  rw [lab_val, lab_val, lab_val, lab_val] at h; exact h

theorem det_loop_ear_lab {N : ℕ} {keep : ℕ → Bool} {E : ℕ → ℕ → Bool} (hE : ∀ a b, E a b = E b a)
    (t x : ℕ) (ht1 : 1 ≤ t) (htN : t ≤ N) (hx1 : 1 ≤ x) (hxN : x ≤ N) (htx : t ≠ x)
    (kt : keep t = true) (kx : keep x = true)
    (hnb : ∀ a, 1 ≤ a → a ≤ N → keep a = true → (E t a = true ↔ a = t ∨ a = x))
    (exx : E x x = true) :
    (Bm N keep E).det = (Bm N (rm1 keep t) (delE E x x)).det := by
  have h := det_loop_ear hE (keep := keep) (E := E) (lab t ht1 htN) (lab x hx1 hxN)
    (by rw [Ne, fin_eq_lab_iff, lab_val]; exact htx)
    (by rw [lab_val]; exact kt) (by rw [lab_val]; exact kx)
    (by
      intro j kj
      rw [lab_val, fin_eq_lab_iff, fin_eq_lab_iff]
      exact hnb (j.val + 1) (by omega) (by omega) kj)
    (by rw [lab_val]; exact exx)
  rw [lab_val, lab_val] at h; exact h

lemma Bm_congr' {N : ℕ} {keep : ℕ → Bool} {E E' : ℕ → ℕ → Bool}
    (h : ∀ a b, 1 ≤ a → 1 ≤ b → keep a = true → keep b = true → E a b = E' a b) :
    Bm N keep E = Bm N keep E' := by
  ext i j
  unfold Bm
  by_cases hk : (keep (i.val + 1) && keep (j.val + 1)) = true
  · simp only [Bool.and_eq_true] at hk
    simp [hk.1, hk.2, h _ _ (by omega) (by omega) hk.1 hk.2]
  · simp [hk]

lemma Bm_keep_congr {N : ℕ} {keep keep' : ℕ → Bool} {E : ℕ → ℕ → Bool}
    (h : ∀ a, 1 ≤ a → keep a = keep' a) : Bm N keep E = Bm N keep' E := by
  ext i j
  unfold Bm
  rw [h (i.val + 1) (by omega), h (j.val + 1) (by omega)]

/-- the distinct positive Fibonacci numbers `1, 2, 3, 5, 8, …` -/
def q (k : ℕ) : ℕ := Nat.fib (k + 2)

lemma q_zero : q 0 = 1 := rfl
lemma q_one : q 1 = 2 := rfl
lemma q_two : q 2 = 3 := rfl
lemma q_add_two (k : ℕ) : q (k + 2) = q (k + 1) + q k := by
  unfold q; rw [show k + 2 + 2 = (k + 2) + 2 from rfl, Nat.fib_add_two]; ring

lemma q_strictMono : StrictMono q := fun _ _ h => Nat.fib_add_two_strictMono h

lemma q_lt_q {a b : ℕ} : q a < q b ↔ a < b := q_strictMono.lt_iff_lt
lemma q_le_q {a b : ℕ} : q a ≤ q b ↔ a ≤ b := q_strictMono.le_iff_le
lemma q_inj {a b : ℕ} : q a = q b ↔ a = b := q_strictMono.injective.eq_iff

lemma q_pos (k : ℕ) : 1 ≤ q k := by
  have := q_le_q.2 (Nat.zero_le k); rw [q_zero] at this; exact this

lemma q_ge (k : ℕ) : k + 1 ≤ q k := by
  induction k with
  | zero => simp [q_zero]
  | succ n ih => have := q_lt_q.2 (Nat.lt_succ_self n); simp only [Nat.succ_eq_add_one] at this ⊢; omega

lemma q_one_le (k : ℕ) : 2 ≤ q (k + 1) := by
  have := q_le_q.2 (Nat.le_add_left 1 k); rw [q_one] at this; exact this

/-- a number strictly between consecutive `q`'s is not a `q` -/
lemma q_window {j n i : ℕ} (h1 : q j < n) (h2 : n < q (j + 3)) (h : q i = n) :
    i = j + 1 ∨ i = j + 2 := by
  subst h
  have a := q_lt_q.1 h1; have b := q_lt_q.1 h2; omega

lemma q_window1 {j n i : ℕ} (h1 : q j < n) (h2 : n < q (j + 2)) (h : q i = n) : i = j + 1 := by
  subst h
  have a := q_lt_q.1 h1; have b := q_lt_q.1 h2; omega

/-- allowed sums: Fibonacci numbers `q i` with `i ∉ X` -/
def isFibX (X : Finset ℕ) (n : ℕ) : Prop := ∃ i < n + 1, i ∉ X ∧ q i = n

instance (X : Finset ℕ) : DecidablePred (isFibX X) := fun n => by
  unfold isFibX; infer_instance

lemma isFibX_iff {X : Finset ℕ} {n : ℕ} : isFibX X n ↔ ∃ i, i ∉ X ∧ q i = n := by
  constructor
  · rintro ⟨i, -, h⟩; exact ⟨i, h⟩
  · rintro ⟨i, h1, h2⟩; exact ⟨i, by have := q_ge i; omega, h1, h2⟩

lemma isFibX_q {X : Finset ℕ} {i : ℕ} (h : i ∉ X) : isFibX X (q i) := isFibX_iff.2 ⟨i, h, rfl⟩

lemma isFibX_q_iff {X : Finset ℕ} {i : ℕ} : isFibX X (q i) ↔ i ∉ X := by
  constructor
  · intro h; obtain ⟨i', h1, h2⟩ := isFibX_iff.1 h; rw [q_inj] at h2; subst h2; exact h1
  · exact isFibX_q

lemma isFibX_insert {X : Finset ℕ} {i n : ℕ} : isFibX (insert i X) n ↔ isFibX X n ∧ n ≠ q i := by
  simp only [isFibX_iff, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨i', ⟨h1, h2⟩, h3⟩
    exact ⟨⟨i', h2, h3⟩, by rw [← h3]; intro h; exact h1 (q_inj.1 h)⟩
  · rintro ⟨⟨i', h2, h3⟩, h4⟩
    exact ⟨i', ⟨by rintro rfl; exact h4 h3.symm, h2⟩, h3⟩

/-- the sum-indicator edge relation -/
def EX (X : Finset ℕ) : ℕ → ℕ → Bool := fun a b => decide (isFibX X (a + b))

lemma EX_symm (X : Finset ℕ) : ∀ a b, EX X a b = EX X b a := by
  intro a b; unfold EX; rw [Nat.add_comm]

/-- Zeckendorf top index -/
def top (m : ℕ) : ℕ := Nat.findGreatest (fun j => q j ≤ m) m

lemma top_spec {m : ℕ} (hm : 1 ≤ m) : q (top m) ≤ m ∧ m < q (top m + 1) := by
  constructor
  · have := Nat.findGreatest_spec (P := fun j => q j ≤ m) (m := 0) (Nat.zero_le m)
      (by rw [q_zero]; exact hm)
    exact this
  · by_contra h
    push Not at h
    have hle : top m + 1 ≤ m := by have := q_ge (top m + 1); omega
    have := Nat.le_findGreatest (P := fun j => q j ≤ m) hle h
    unfold top at this; omega

lemma top_unique {m j : ℕ} (h1 : q j ≤ m) (h2 : m < q (j + 1)) : top m = j := by
  have hm : 1 ≤ m := le_trans (q_pos j) h1
  obtain ⟨a, b⟩ := top_spec hm
  have c := q_lt_q.1 (lt_of_le_of_lt h1 b)
  have e := q_lt_q.1 (lt_of_le_of_lt a h2)
  omega

lemma top_lt {m j : ℕ} (hm : 1 ≤ m) (h : m < q (j + 1)) : top m ≤ j := by
  have := (top_spec hm).1
  have := q_lt_q.1 (lt_of_le_of_lt this h); omega

lemma qrels (k : ℕ) : q (k + 2) = q (k + 1) + q k ∧ q (k + 3) = q (k + 2) + q (k + 1) ∧
    q (k + 4) = q (k + 3) + q (k + 2) ∧ q (k + 5) = q (k + 4) + q (k + 3) ∧
    1 ≤ q k ∧ 2 ≤ q (k + 1) ∧ q k < q (k + 1) := by
  refine ⟨q_add_two k, q_add_two (k + 1), q_add_two (k + 2), q_add_two (k + 3), q_pos k,
    q_one_le k, q_lt_q.2 (Nat.lt_succ_self k)⟩

lemma q_win34 {k n i : ℕ} (h1 : q (k + 2) < n) (h2 : n < q (k + 5)) (h : q i = n) :
    i = k + 3 ∨ i = k + 4 := q_window (j := k + 2) h1 h2 h

lemma q_win2 {k n i : ℕ} (h1 : q (k + 1) < n) (h2 : n < q (k + 3)) (h : q i = n) :
    i = k + 2 := q_window1 (j := k + 1) h1 h2 h

lemma q_win3 {k n i : ℕ} (h1 : q (k + 2) < n) (h2 : n < q (k + 4)) (h : q i = n) :
    i = k + 3 := q_window1 (j := k + 2) h1 h2 h

/-- mask after removing `c` pendant pairs from the top block -/
def keep1a (k d c : ℕ) : ℕ → Bool := fun a =>
  decide (a ≤ q (k + 2) + d ∧ ¬(q (k + 2) < a ∧ a ≤ q (k + 2) + c) ∧
    ¬(q (k + 1) - c ≤ a ∧ a < q (k + 1)))

theorem phase1a (k d N K : ℕ) (X : Finset ℕ) (hd : d < q (k + 1)) (hN : q (k + 2) + d ≤ N)
    (hK : K ≤ d) (hX3 : k + 3 ∉ X)
    (hfar : ∀ t, q (k + 2) < t → t ≤ q (k + 2) + K → k + 4 ∈ X ∨ q (k + 2) + d < q (k + 4) - t) :
    ∀ c ≤ K, (Bm N (keep1a k d 0) (EX X)).det = (-1) ^ c * (Bm N (keep1a k d c) (EX X)).det := by
  obtain ⟨r2, r3, r4, r5, p0, p1, p01⟩ := qrels k
  intro c
  induction c with
  | zero => intro _; simp
  | succ c ih =>
    intro hc
    rw [ih (by omega)]
    have ht1 : 1 ≤ q (k + 2) + c + 1 := by omega
    have htN : q (k + 2) + c + 1 ≤ N := by omega
    have hs1 : 1 ≤ q (k + 1) - c - 1 := by omega
    have hsN : q (k + 1) - c - 1 ≤ N := by omega
    have hts : q (k + 2) + c + 1 ≠ q (k + 1) - c - 1 := by omega
    have hstep := det_pendant_lab (N := N) (keep := keep1a k d c) (E := EX X) (EX_symm X)
      (q (k + 2) + c + 1) (q (k + 1) - c - 1) ht1 htN hs1 hsN hts
      (by simp only [keep1a, decide_eq_true_eq]; omega)
      (by simp only [keep1a, decide_eq_true_eq]; omega)
      (by
        intro a ha1 haN ka
        simp only [keep1a, decide_eq_true_eq] at ka
        simp only [EX, decide_eq_true_eq]
        constructor
        · intro hf
          obtain ⟨i, hi, hqi⟩ := isFibX_iff.1 hf
          rcases q_win34 (k := k) (by omega) (by omega) hqi with h | h
          · subst h; omega
          · subst h
            rcases hfar (q (k + 2) + c + 1) (by omega) (by omega) with h' | h'
            · exact absurd h' hi
            · omega
        · intro has
          exact isFibX_iff.2 ⟨k + 3, hX3, by omega⟩)
    rw [hstep]
    have hk : rm2 (keep1a k d c) (q (k + 2) + c + 1) (q (k + 1) - c - 1) = keep1a k d (c + 1) := by
      funext a
      rw [Bool.eq_iff_iff]
      simp only [rm2, keep1a, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
      omega
    rw [hk, pow_succ]; ring

/-- mask during the ear phase (top block `T2`) -/
def keep1b (k d x : ℕ) : ℕ → Bool := fun a =>
  decide (a ≤ q (k + 2) + d ∧ ¬(q (k + 2) < a ∧ a ≤ q (k + 2) + (q (k + 1) - 1 - d)) ∧
    ¬(d + 1 ≤ a ∧ a < q (k + 1)) ∧
    ¬(q (k + 2) < a ∧ min (a - q (k + 2)) (q (k + 1) - (a - q (k + 2))) < x))

/-- edges during the ear phase: `q (k+1)`-sums with small end below `x` are deleted -/
def E1b (k : ℕ) (X : Finset ℕ) (x : ℕ) : ℕ → ℕ → Bool := fun a b =>
  decide (isFibX X (a + b) ∧ ¬(a + b = q (k + 1) ∧ min a b < x))

lemma E1b_symm (k : ℕ) (X : Finset ℕ) (x : ℕ) : ∀ a b, E1b k X x a b = E1b k X x b a := by
  intro a b; unfold E1b; rw [Nat.add_comm, min_comm]

theorem phase1b_ears (k d N : ℕ) (X : Finset ℕ) (hd : d < q (k + 1)) (h2d : q (k + 1) ≤ 2 * d)
    (hN : q (k + 2) + d ≤ N) (hX1 : k + 1 ∉ X) (hX3 : k + 3 ∉ X) (hX4 : k + 4 ∉ X) :
    ∀ e, q (k + 1) - d + e ≤ (q (k + 1) + 1) / 2 →
      (Bm N (keep1b k d (q (k + 1) - d)) (E1b k X (q (k + 1) - d))).det =
      (-1) ^ e * (Bm N (keep1b k d (q (k + 1) - d + e)) (E1b k X (q (k + 1) - d + e))).det := by
  obtain ⟨r2, r3, r4, r5, p0, p1, p01⟩ := qrels k
  intro e
  induction e with
  | zero => intro _; simp
  | succ e ih =>
    intro he
    rw [ih (by omega)]
    -- the ear at `x`
    have hx2 : 2 * (q (k + 1) - d + e) < q (k + 1) := by omega
    have hstep := det_ear_lab (N := N) (keep := keep1b k d (q (k + 1) - d + e))
      (E := E1b k X (q (k + 1) - d + e)) (E1b_symm k X _)
      (q (k + 2) + (q (k + 1) - d + e)) (q (k + 2) + (q (k + 1) - (q (k + 1) - d + e)))
      (q (k + 1) - d + e) (q (k + 1) - (q (k + 1) - d + e))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp only [keep1b, decide_eq_true_eq]; omega)
      (by simp only [keep1b, decide_eq_true_eq]; omega)
      (by simp only [keep1b, decide_eq_true_eq]; omega)
      (by simp only [keep1b, decide_eq_true_eq]; omega)
      (by
        intro a ha1 haN ka
        simp only [keep1b, decide_eq_true_eq] at ka
        simp only [E1b, decide_eq_true_eq]
        constructor
        · rintro ⟨hf, -⟩
          obtain ⟨i, hi, hqi⟩ := isFibX_iff.1 hf
          rcases q_win34 (k := k) (by omega) (by omega) hqi with h | h <;> subst h <;> omega
        · rintro (h | h)
          · exact ⟨isFibX_iff.2 ⟨k + 4, hX4, by omega⟩, by omega⟩
          · exact ⟨isFibX_iff.2 ⟨k + 3, hX3, by omega⟩, by omega⟩)
      (by
        intro a ha1 haN ka
        simp only [keep1b, decide_eq_true_eq] at ka
        simp only [E1b, decide_eq_true_eq]
        constructor
        · rintro ⟨hf, -⟩
          obtain ⟨i, hi, hqi⟩ := isFibX_iff.1 hf
          rcases q_win34 (k := k) (by omega) (by omega) hqi with h | h <;> subst h <;> omega
        · rintro (h | h)
          · exact ⟨isFibX_iff.2 ⟨k + 4, hX4, by omega⟩, by omega⟩
          · exact ⟨isFibX_iff.2 ⟨k + 3, hX3, by omega⟩, by omega⟩)
      (by
        simp only [E1b, decide_eq_true_eq]
        exact ⟨isFibX_iff.2 ⟨k + 1, hX1, by omega⟩, by omega⟩)
    rw [hstep]
    have hk : rm2 (keep1b k d (q (k + 1) - d + e)) (q (k + 2) + (q (k + 1) - d + e))
        (q (k + 2) + (q (k + 1) - (q (k + 1) - d + e))) = keep1b k d (q (k + 1) - d + (e + 1)) := by
      funext a
      rw [Bool.eq_iff_iff]
      simp only [rm2, keep1b, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
      omega
    rw [hk]
    have hE : Bm N (keep1b k d (q (k + 1) - d + (e + 1)))
        (delE (E1b k X (q (k + 1) - d + e)) (q (k + 1) - d + e) (q (k + 1) - (q (k + 1) - d + e))) =
        Bm N (keep1b k d (q (k + 1) - d + (e + 1))) (E1b k X (q (k + 1) - d + (e + 1))) := by
      apply Bm_congr'
      intro a b ha hb _ _
      rw [Bool.eq_iff_iff, delE_true]
      simp only [E1b, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
    rw [hE, pow_succ]; ring

theorem phase1b_loop (k d N : ℕ) (X : Finset ℕ) (hd : d < q (k + 1)) (h2d : q (k + 1) ≤ 2 * d)
    (hN : q (k + 2) + d ≤ N) (hX1 : k + 1 ∉ X) (hX3 : k + 3 ∉ X) (hX4 : k + 4 ∉ X)
    (x : ℕ) (hx : 2 * x = q (k + 1)) :
    (Bm N (keep1b k d x) (E1b k X x)).det = (Bm N (keep1b k d (x + 1)) (E1b k X (x + 1))).det := by
  obtain ⟨r2, r3, r4, r5, p0, p1, p01⟩ := qrels k
  have hstep := det_loop_ear_lab (N := N) (keep := keep1b k d x)
      (E := E1b k X x) (E1b_symm k X _) (q (k + 2) + x) x
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp only [keep1b, decide_eq_true_eq]; omega)
      (by simp only [keep1b, decide_eq_true_eq]; omega)
      (by
        intro a ha1 haN ka
        simp only [keep1b, decide_eq_true_eq] at ka
        simp only [E1b, decide_eq_true_eq]
        constructor
        · rintro ⟨hf, -⟩
          obtain ⟨i, hi, hqi⟩ := isFibX_iff.1 hf
          rcases q_win34 (k := k) (by omega) (by omega) hqi with h | h <;> subst h <;> omega
        · rintro (h | h)
          · exact ⟨isFibX_iff.2 ⟨k + 4, hX4, by omega⟩, by omega⟩
          · exact ⟨isFibX_iff.2 ⟨k + 3, hX3, by omega⟩, by omega⟩)
      (by
        simp only [E1b, decide_eq_true_eq]
        exact ⟨isFibX_iff.2 ⟨k + 1, hX1, by omega⟩, by omega⟩)
  rw [hstep]
  have hk : rm1 (keep1b k d x) (q (k + 2) + x) = keep1b k d (x + 1) := by
    funext a
    rw [Bool.eq_iff_iff]
    simp only [rm1, keep1b, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    omega
  rw [hk]
  congr 1
  apply Bm_congr'
  intro a b ha hb _ _
  rw [Bool.eq_iff_iff, delE_true]
  simp only [E1b, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩

theorem phase1_beta (k d N : ℕ) (X : Finset ℕ) (hd : d < q (k + 1)) (h2d : q (k + 1) ≤ 2 * d)
    (hN : q (k + 2) + d ≤ N) (hX1 : k + 1 ∉ X) (hX3 : k + 3 ∉ X) (hX4 : k + 4 ∉ X) :
    (Bm N (fun a => decide (a ≤ q (k + 2) + d)) (EX X)).det =
      (-1) ^ (q (k + 1) - 1 - d) * (-1) ^ ((q (k + 1) + 1) / 2 - (q (k + 1) - d)) *
      (Bm N (fun a => decide (a ≤ d ∨ (q (k + 1) ≤ a ∧ a ≤ q (k + 2))))
        (EX (insert (k + 1) X))).det := by
  obtain ⟨r2, r3, r4, r5, p0, p1, p01⟩ := qrels k
  have e0 : (fun a => decide (a ≤ q (k + 2) + d)) = keep1a k d 0 := by
    funext a; rw [Bool.eq_iff_iff]; simp only [keep1a, decide_eq_true_eq]; omega
  rw [e0, phase1a k d N (q (k + 1) - 1 - d) X hd hN (by omega) hX3
    (by intro t h1 h2; right; omega) _ le_rfl]
  have e1 : Bm N (keep1a k d (q (k + 1) - 1 - d)) (EX X) =
      Bm N (keep1b k d (q (k + 1) - d)) (E1b k X (q (k + 1) - d)) := by
    rw [Bm_keep_congr (keep' := keep1b k d (q (k + 1) - d))]
    · apply Bm_congr'
      intro a b ha hb ka kb
      simp only [keep1b, decide_eq_true_eq] at ka kb
      rw [Bool.eq_iff_iff]; simp only [EX, E1b, decide_eq_true_eq]
      constructor
      · intro h; exact ⟨h, by omega⟩
      · exact fun h => h.1
    · intro a ha; rw [Bool.eq_iff_iff]; simp only [keep1a, keep1b, decide_eq_true_eq]; omega
  rw [e1, phase1b_ears k d N X hd h2d hN hX1 hX3 hX4 ((q (k + 1) + 1) / 2 - (q (k + 1) - d))
    (by omega)]
  have e2 : (Bm N (keep1b k d (q (k + 1) - d + ((q (k + 1) + 1) / 2 - (q (k + 1) - d))))
      (E1b k X (q (k + 1) - d + ((q (k + 1) + 1) / 2 - (q (k + 1) - d))))).det =
      (Bm N (keep1b k d (q (k + 1) / 2 + 1)) (E1b k X (q (k + 1) / 2 + 1))).det := by
    rcases Nat.even_or_odd (q (k + 1)) with ⟨r, hr⟩ | ⟨r, hr⟩
    · have h1 : q (k + 1) - d + ((q (k + 1) + 1) / 2 - (q (k + 1) - d)) = r := by omega
      have h2 : q (k + 1) / 2 + 1 = r + 1 := by omega
      rw [h1, h2]
      exact phase1b_loop k d N X hd h2d hN hX1 hX3 hX4 r (by omega)
    · have h1 : q (k + 1) - d + ((q (k + 1) + 1) / 2 - (q (k + 1) - d)) = q (k + 1) / 2 + 1 := by
        omega
      rw [h1]
  rw [e2]
  have e3 : Bm N (keep1b k d (q (k + 1) / 2 + 1)) (E1b k X (q (k + 1) / 2 + 1)) =
      Bm N (fun a => decide (a ≤ d ∨ (q (k + 1) ≤ a ∧ a ≤ q (k + 2)))) (EX (insert (k + 1) X)) := by
    rw [Bm_keep_congr (keep' := fun a => decide (a ≤ d ∨ (q (k + 1) ≤ a ∧ a ≤ q (k + 2))))]
    · apply Bm_congr'
      intro a b ha hb _ _
      rw [Bool.eq_iff_iff]; simp only [EX, E1b, decide_eq_true_eq, isFibX_insert]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · intro a ha; rw [Bool.eq_iff_iff]; simp only [keep1b, decide_eq_true_eq]; omega
  rw [e3]; ring

theorem phase1_nobeta (k d N : ℕ) (X : Finset ℕ) (hd : d < q (k + 1))
    (hN : q (k + 2) + d ≤ N) (hX3 : k + 3 ∉ X) (hnb : k + 4 ∈ X ∨ 2 * d < q (k + 1)) :
    (Bm N (fun a => decide (a ≤ q (k + 2) + d)) (EX X)).det =
      (-1) ^ d * (Bm N (fun a => decide (a ≤ q (k + 1) - 1 - d ∨ (q (k + 1) ≤ a ∧ a ≤ q (k + 2))))
        (EX X)).det := by
  obtain ⟨r2, r3, r4, r5, p0, p1, p01⟩ := qrels k
  have e0 : (fun a => decide (a ≤ q (k + 2) + d)) = keep1a k d 0 := by
    funext a; rw [Bool.eq_iff_iff]; simp only [keep1a, decide_eq_true_eq]; omega
  rw [e0, phase1a k d N d X hd hN le_rfl hX3
    (by intro t h1 h2; rcases hnb with h | h; exact Or.inl h; right; omega) _ le_rfl]
  congr 2
  apply Bm_keep_congr
  intro a ha; rw [Bool.eq_iff_iff]; simp only [keep1a, decide_eq_true_eq]; omega

/-- mask during the `B`-block phase -/
def keep2 (k m' v : ℕ) : ℕ → Bool := fun a =>
  decide (a ≤ m' ∨ (q (k + 1) + v ≤ a ∧ a ≤ q (k + 2) - v))

/-- edges during the `B`-block phase -/
def E2 (k : ℕ) (Y : Finset ℕ) (v : ℕ) : ℕ → ℕ → Bool := fun a b =>
  decide (isFibX Y (a + b) ∧ ¬(k + 2 ∉ Y ∧ a + b = q k ∧ min a b < v))

lemma E2_symm (k : ℕ) (Y : Finset ℕ) (v : ℕ) : ∀ a b, E2 k Y v a b = E2 k Y v b a := by
  intro a b; unfold E2; rw [Nat.add_comm, min_comm]


lemma E2_succ {k : ℕ} {Y : Finset ℕ} {v a b : ℕ} (h : k + 2 ∈ Y ∨ a + b ≠ q k ∨ min a b ≠ v) :
    E2 k Y v a b = E2 k Y (v + 1) a b := by
  rw [Bool.eq_iff_iff]; simp only [E2, decide_eq_true_eq]
  rcases h with h | h | h
  · simp [h]
  · constructor
    · rintro ⟨h1, -⟩; exact ⟨h1, fun h' => h h'.2.1⟩
    · rintro ⟨h1, -⟩; exact ⟨h1, fun h' => h h'.2.1⟩
  · constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h' => h2 ⟨h'.1, h'.2.1, by omega⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h' => h2 ⟨h'.1, h'.2.1, by omega⟩⟩

lemma E2_succ_false {k : ℕ} {Y : Finset ℕ} {v a b : ℕ} (hY : k + 2 ∉ Y) (h1 : a + b = q k)
    (h2 : min a b = v) : E2 k Y (v + 1) a b = false := by
  simp only [E2, decide_eq_false_iff_not, not_and]
  intro _ h; exact h hY h1 (by omega)

/-- after deleting the pair `{x, y}` with `x + y = q k`, `min = v`, the edges are those of `v + 1` -/
lemma E2_del {k : ℕ} {Y : Finset ℕ} {v x y : ℕ} (hY : k + 2 ∉ Y) (hxy : x + y = q k)
    (hm : min x y = v) (a b : ℕ) :
    delE (E2 k Y v) x y a b = E2 k Y (v + 1) a b := by
  by_cases hp : (a = x ∧ b = y) ∨ (a = y ∧ b = x)
  · have : delE (E2 k Y v) x y a b = false := by
      cases h : delE (E2 k Y v) x y a b
      · rfl
      · exact absurd hp (delE_true.1 h).2
    rw [this, E2_succ_false hY (by omega) (by omega)]
  · rw [delE_eq hp]
    apply E2_succ
    right
    by_cases hs : a + b = q k
    · right; omega
    · left; exact hs

/-- neighbours of `b = q (k+2) - v` -/
lemma nb_b (k m' v : ℕ) (Y : Finset ℕ) (hm : m' < q (k + 1)) (hv : 2 * v ≤ q k) (hY3 : k + 3 ∉ Y)
    (a : ℕ) (ha : 1 ≤ a) (ka : keep2 k m' v a = true) :
    E2 k Y v (q (k + 2) - v) a = true ↔
      a = q (k + 1) + v ∨ (a = v ∧ k + 2 ∉ Y ∧ 1 ≤ v ∧ v ≤ m') := by
  obtain ⟨r2, r3, r4, r5, p0, p1, p01⟩ := qrels k
  simp only [keep2, decide_eq_true_eq] at ka
  simp only [E2, decide_eq_true_eq]
  constructor
  · rintro ⟨hf, -⟩
    obtain ⟨i, hi, hqi⟩ := isFibX_iff.1 hf
    rcases ka with ka | ka
    · have := q_win2 (k := k) (by omega) (by omega) hqi
      subst this; right; exact ⟨by omega, hi, by omega, by omega⟩
    · have := q_win3 (k := k) (by omega) (by omega) hqi
      subst this; left; omega
  · rintro (h | ⟨h1, h2, h3, h4⟩)
    · exact ⟨isFibX_iff.2 ⟨k + 3, hY3, by omega⟩, by omega⟩
    · exact ⟨isFibX_iff.2 ⟨k + 2, h2, by omega⟩, by omega⟩

/-- neighbours of `b' = q (k+1) + v` -/
lemma nb_b' (k m' v : ℕ) (Y : Finset ℕ) (hm : m' < q (k + 1)) (hv : 2 * v ≤ q k) (hY3 : k + 3 ∉ Y)
    (a : ℕ) (ha : 1 ≤ a) (ka : keep2 k m' v a = true) :
    E2 k Y v (q (k + 1) + v) a = true ↔
      a = q (k + 2) - v ∨ (a = q k - v ∧ k + 2 ∉ Y ∧ q k - v ≤ m') := by
  obtain ⟨r2, r3, r4, r5, p0, p1, p01⟩ := qrels k
  simp only [keep2, decide_eq_true_eq] at ka
  simp only [E2, decide_eq_true_eq]
  constructor
  · rintro ⟨hf, -⟩
    obtain ⟨i, hi, hqi⟩ := isFibX_iff.1 hf
    rcases ka with ka | ka
    · have := q_win2 (k := k) (by omega) (by omega) hqi
      subst this; right; exact ⟨by omega, hi, by omega⟩
    · have := q_win3 (k := k) (by omega) (by omega) hqi
      subst this; left; omega
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact ⟨isFibX_iff.2 ⟨k + 3, hY3, by omega⟩, by omega⟩
    · exact ⟨isFibX_iff.2 ⟨k + 2, h2, by omega⟩, by omega⟩

theorem phase2_pairs (k m' N : ℕ) (Y : Finset ℕ) (hm : m' < q (k + 1)) (hN : q (k + 2) ≤ N)
    (hY0 : k ∉ Y) (hY3 : k + 3 ∉ Y) :
    ∀ v, 2 * v ≤ q k + 1 →
      (Bm N (keep2 k m' 0) (E2 k Y 0)).det = (-1) ^ v * (Bm N (keep2 k m' v) (E2 k Y v)).det := by
  obtain ⟨r2, r3, r4, r5, p0, p1, p01⟩ := qrels k
  intro v
  induction v with
  | zero => intro _; simp
  | succ v ih =>
    intro hv
    rw [ih (by omega)]
    have hv2 : 2 * v < q k := by omega
    have hk : rm2 (keep2 k m' v) (q (k + 2) - v) (q (k + 1) + v) = keep2 k m' (v + 1) := by
      funext a
      rw [Bool.eq_iff_iff]
      simp only [rm2, keep2, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
      omega
    have kb : keep2 k m' v (q (k + 2) - v) = true := by
      simp only [keep2, decide_eq_true_eq]; omega
    have kb' : keep2 k m' v (q (k + 1) + v) = true := by
      simp only [keep2, decide_eq_true_eq]; omega
    have hstep : (Bm N (keep2 k m' v) (E2 k Y v)).det =
        - (Bm N (keep2 k m' (v + 1)) (E2 k Y (v + 1))).det := by
      by_cases cA : k + 2 ∉ Y ∧ 1 ≤ v ∧ v ≤ m'
      · by_cases cC : q k - v ≤ m'
        · -- ear
          rw [det_ear_lab (E2_symm k Y v) (q (k + 2) - v) (q (k + 1) + v) (q k - v) v
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            kb kb' (by simp only [keep2, decide_eq_true_eq]; omega)
            (by simp only [keep2, decide_eq_true_eq]; omega)
            (by
              intro a ha _ ka
              rw [nb_b k m' v Y hm (by omega) hY3 a ha ka]
              constructor
              · rintro (h | ⟨h, -⟩); exact Or.inl h; exact Or.inr h
              · rintro (h | h); exact Or.inl h; exact Or.inr ⟨h, cA⟩)
            (by
              intro a ha _ ka
              rw [nb_b' k m' v Y hm (by omega) hY3 a ha ka]
              constructor
              · rintro (h | ⟨h, -⟩); exact Or.inl h; exact Or.inr h
              · rintro (h | h); exact Or.inl h; exact Or.inr ⟨h, cA.1, cC⟩)
            (by
              simp only [E2, decide_eq_true_eq]
              exact ⟨isFibX_iff.2 ⟨k, hY0, by omega⟩, by omega⟩), hk]
          congr 2
          apply Bm_congr'
          intro a b _ _ _ _
          exact E2_del cA.1 (by omega) (by omega) a b
        · -- b' is pendant at b
          rw [det_pendant_lab (E2_symm k Y v) (q (k + 1) + v) (q (k + 2) - v)
            (by omega) (by omega) (by omega) (by omega) (by omega) kb' kb
            (by
              intro a ha _ ka
              rw [nb_b' k m' v Y hm (by omega) hY3 a ha ka]
              constructor
              · rintro (h | ⟨h, -, h'⟩); exact h; exact absurd h' cC
              · intro h; exact Or.inl h), rm2_comm, hk]
          congr 2
          apply Bm_congr'
          intro a b ha hb ka kb
          simp only [keep2, decide_eq_true_eq] at ka kb
          apply E2_succ; right
          by_cases hs : a + b = q k
          · right; omega
          · left; exact hs
      · -- b is pendant at b'
        rw [det_pendant_lab (E2_symm k Y v) (q (k + 2) - v) (q (k + 1) + v)
          (by omega) (by omega) (by omega) (by omega) (by omega) kb kb'
          (by
            intro a ha _ ka
            rw [nb_b k m' v Y hm (by omega) hY3 a ha ka]
            constructor
            · rintro (h | ⟨-, h'⟩); exact h; exact absurd h' cA
            · intro h; exact Or.inl h), hk]
        congr 2
        apply Bm_congr'
        intro a b ha hb ka kb
        simp only [keep2, decide_eq_true_eq] at ka kb
        apply E2_succ
        by_cases hY : k + 2 ∈ Y
        · left; exact hY
        · right
          by_cases hs : a + b = q k
          · right; intro hmin; exact cA ⟨hY, by omega, by omega⟩
          · left; exact hs
    rw [hstep, pow_succ]; ring

theorem phase2_fixed (k m' N : ℕ) (Y : Finset ℕ) (hm : m' < q (k + 1)) (hN : q (k + 2) ≤ N)
    (hY0 : k ∉ Y) (hY3 : k + 3 ∉ Y) (v : ℕ) (hv : 2 * v = q k) :
    (Bm N (keep2 k m' v) (E2 k Y v)).det = (Bm N (keep2 k m' (v + 1)) (E2 k Y (v + 1))).det := by
  obtain ⟨r2, r3, r4, r5, p0, p1, p01⟩ := qrels k
  have hk : rm1 (keep2 k m' v) (q (k + 2) - v) = keep2 k m' (v + 1) := by
    funext a
    rw [Bool.eq_iff_iff]
    simp only [rm1, keep2, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    omega
  have kb : keep2 k m' v (q (k + 2) - v) = true := by
    simp only [keep2, decide_eq_true_eq]; omega
  by_cases cA : k + 2 ∉ Y ∧ v ≤ m'
  · rw [det_loop_ear_lab (E2_symm k Y v) (q (k + 2) - v) v
      (by omega) (by omega) (by omega) (by omega) (by omega) kb
      (by simp only [keep2, decide_eq_true_eq]; omega)
      (by
        intro a ha _ ka
        rw [nb_b k m' v Y hm (by omega) hY3 a ha ka]
        constructor
        · rintro (h | ⟨h, -⟩); left; omega; exact Or.inr h
        · rintro (h | h); left; omega; exact Or.inr ⟨h, cA.1, by omega, cA.2⟩)
      (by
        simp only [E2, decide_eq_true_eq]
        exact ⟨isFibX_iff.2 ⟨k, hY0, by omega⟩, by omega⟩), hk]
    congr 1
    apply Bm_congr'
    intro a b _ _ _ _
    exact E2_del cA.1 (by omega) (by omega) a b
  · rw [Bm_loop_lab (E2_symm k Y v) (q (k + 2) - v) (by omega) (by omega) kb
      (by
        intro a ha _ ka
        rw [nb_b k m' v Y hm (by omega) hY3 a ha ka]
        constructor
        · rintro (h | ⟨h, h2, -, h4⟩); omega; exact absurd ⟨h2, h4⟩ cA
        · intro h; left; omega), hk]
    congr 1
    apply Bm_congr'
    intro a b ha hb ka kb
    simp only [keep2, decide_eq_true_eq] at ka kb
    apply E2_succ
    by_cases hY : k + 2 ∈ Y
    · left; exact hY
    · right
      by_cases hs : a + b = q k
      · right; intro hmin; exact cA ⟨hY, by omega⟩
      · left; exact hs

/-- the full `B`-block phase -/
theorem phase2 (k m' N : ℕ) (Y : Finset ℕ) (hm : m' < q (k + 1)) (hN : q (k + 2) ≤ N)
    (hY0 : k ∉ Y) (hY3 : k + 3 ∉ Y) :
    (Bm N (fun a => decide (a ≤ m' ∨ (q (k + 1) ≤ a ∧ a ≤ q (k + 2)))) (EX Y)).det =
      (-1) ^ ((q k + 1) / 2) *
      (Bm N (fun a => decide (a ≤ m')) (EX (if k + 2 ∈ Y then Y else insert k Y))).det := by
  obtain ⟨r2, r3, r4, r5, p0, p1, p01⟩ := qrels k
  have e0 : Bm N (fun a => decide (a ≤ m' ∨ (q (k + 1) ≤ a ∧ a ≤ q (k + 2)))) (EX Y) =
      Bm N (keep2 k m' 0) (E2 k Y 0) := by
    rw [Bm_keep_congr (keep' := keep2 k m' 0)]
    · apply Bm_congr'
      intro a b _ _ _ _
      rw [Bool.eq_iff_iff]; simp only [EX, E2, decide_eq_true_eq]
      constructor
      · intro h; exact ⟨h, fun h' => by omega⟩
      · exact fun h => h.1
    · intro a _; rw [Bool.eq_iff_iff]; simp only [keep2, decide_eq_true_eq]; omega
  rw [e0, phase2_pairs k m' N Y hm hN hY0 hY3 ((q k + 1) / 2) (by omega)]
  have e1 : (Bm N (keep2 k m' ((q k + 1) / 2)) (E2 k Y ((q k + 1) / 2))).det =
      (Bm N (keep2 k m' (q k / 2 + 1)) (E2 k Y (q k / 2 + 1))).det := by
    rcases Nat.even_or_odd (q k) with ⟨r, hr⟩ | ⟨r, hr⟩
    · have h1 : (q k + 1) / 2 = r := by omega
      have h2 : q k / 2 + 1 = r + 1 := by omega
      rw [h1, h2]
      exact phase2_fixed k m' N Y hm hN hY0 hY3 r (by omega)
    · have h1 : (q k + 1) / 2 = q k / 2 + 1 := by omega
      rw [h1]
  rw [e1]
  congr 2
  rw [Bm_keep_congr (keep' := fun a => decide (a ≤ m'))]
  · apply Bm_congr'
    intro a b _ _ _ _
    rw [Bool.eq_iff_iff]; simp only [EX, E2, decide_eq_true_eq]
    split_ifs with hY
    · constructor
      · exact fun h => h.1
      · intro h; exact ⟨h, fun h' => h'.1 hY⟩
    · rw [isFibX_insert]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h' => h2 ⟨hY, h', by omega⟩⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h' => h2 h'.2.1⟩
  · intro a _; rw [Bool.eq_iff_iff]; simp only [keep2, decide_eq_true_eq]; omega

/-- The signed reduction (fuel-bounded recursion).  `fdetAux fuel m X` is the determinant of the
`m × m` matrix `[i + j = q t for some t ∉ X]`. -/
def fdetAux : ℕ → ℕ → Finset ℕ → ℤ
  | 0, _, _ => 0
  | fuel + 1, m, X =>
    if m = 0 then 1
    else if m = 1 then (if 1 ∈ X then 0 else 1)
    else if m = 2 then (if 2 ∈ X then 0 else -1)
    else
      if top m - 2 + 3 ∈ X then 0
      else if top m - 2 + 4 ∉ X ∧ q (top m - 2 + 1) ≤ 2 * (m - q (top m - 2 + 2)) then
        (-1) ^ (q (top m - 2 + 1) - 1 - (m - q (top m - 2 + 2))) *
        (-1) ^ ((q (top m - 2 + 1) + 1) / 2 - (q (top m - 2 + 1) - (m - q (top m - 2 + 2)))) *
        ((-1) ^ ((q (top m - 2) + 1) / 2) *
        fdetAux fuel (m - q (top m - 2 + 2))
          (if top m - 2 + 2 ∈ insert (top m - 2 + 1) X then insert (top m - 2 + 1) X
            else insert (top m - 2) (insert (top m - 2 + 1) X)))
      else
        (-1) ^ (m - q (top m - 2 + 2)) *
        ((-1) ^ ((q (top m - 2) + 1) / 2) *
        fdetAux fuel (q (top m - 2 + 1) - 1 - (m - q (top m - 2 + 2)))
          (if top m - 2 + 2 ∈ X then X else insert (top m - 2) X))

lemma Bm_empty (N : ℕ) (E : ℕ → ℕ → Bool) : Bm N (fun a => decide (a ≤ 0)) E = 1 := by
  ext i j
  unfold Bm
  have : decide (i.val + 1 ≤ 0) = false := by simp
  simp [this, Matrix.one_apply]

theorem det_eq_fdetAux : ∀ fuel m (X : Finset ℕ) N, m < fuel → m ≤ N → (∀ i ∈ X, top m ≤ i) →
    (Bm N (fun a => decide (a ≤ m)) (EX X)).det = fdetAux fuel m X := by
  intro fuel
  induction fuel with
  | zero => intro m X N h; omega
  | succ fuel ih =>
    intro m X N hm hN hX
    unfold fdetAux
    by_cases m0 : m = 0
    · subst m0; rw [Bm_empty]; simp
    by_cases m1 : m = 1
    · subst m1
      simp only [one_ne_zero, ite_false, ite_true]
      by_cases h1 : 1 ∈ X
      · rw [ite_eq_left h1]
        apply det_isolated_lab 1 le_rfl hN (by simp)
        intro a ha _ ka
        simp only [decide_eq_true_eq] at ka
        have : a = 1 := by omega
        subst this
        simp only [EX, decide_eq_false_iff_not]
        rw [show 1 + 1 = q 1 from rfl, isFibX_q_iff]; simpa using h1
      · rw [ite_eq_right h1, Bm_loop_lab (EX_symm X) 1 le_rfl hN (by simp)]
        · have : rm1 (fun a => decide (a ≤ 1)) 1 = fun a => decide (a ≤ 0) := by
            funext a; rw [Bool.eq_iff_iff]; simp [rm1]; omega
          rw [this, Bm_empty, det_one]
        · intro a ha _ ka
          simp only [decide_eq_true_eq] at ka
          have : a = 1 := by omega
          subst this
          simp only [EX, decide_eq_true_eq, true_iff]
          rw [show 1 + 1 = q 1 from rfl, isFibX_q_iff]; exact iff_true_intro h1
    by_cases m2 : m = 2
    · subst m2
      simp only [OfNat.ofNat_ne_zero, ite_false, OfNat.ofNat_ne_one, ite_true]
      have e22 : ∀ Y : Finset ℕ, EX Y 2 2 = false := by
        intro Y
        simp only [EX, decide_eq_false_iff_not]
        intro h
        obtain ⟨i, -, hi⟩ := isFibX_iff.1 h
        have a := q_lt_q.1 (show q 2 < q i by rw [hi, q_two]; norm_num)
        have b := q_lt_q.1 (show q i < q 3 by rw [hi]; decide)
        omega
      by_cases h2 : 2 ∈ X
      · rw [ite_eq_left h2]
        apply det_isolated_lab 2 (by norm_num) hN (by simp)
        intro a ha _ ka
        simp only [decide_eq_true_eq] at ka
        rcases (show a = 1 ∨ a = 2 by omega) with rfl | rfl
        · simp only [EX, decide_eq_false_iff_not]
          rw [show 2 + 1 = q 2 from rfl, isFibX_q_iff]; simpa using h2
        · exact e22 X
      · rw [ite_eq_right h2, det_pendant_lab (EX_symm X) 2 1 (by norm_num) hN le_rfl (by omega)
          (by norm_num) (by simp) (by simp)]
        · have : rm2 (fun a => decide (a ≤ 2)) 2 1 = fun a => decide (a ≤ 0) := by
            funext a; rw [Bool.eq_iff_iff]; simp [rm2]; omega
          rw [this, Bm_empty, det_one]
        · intro a ha _ ka
          simp only [decide_eq_true_eq] at ka
          rcases (show a = 1 ∨ a = 2 by omega) with rfl | rfl
          · simp only [EX, decide_eq_true_eq, true_iff]
            rw [show 2 + 1 = q 2 from rfl, isFibX_q_iff]; exact iff_true_intro h2
          · simp [e22 X]
    simp only [m0, m1, m2, ite_false]
    -- general step
    have m3 : 3 ≤ m := by omega
    obtain ⟨ht1, ht2⟩ := top_spec (m := m) (by omega)
    have htop : 2 ≤ top m := by
      by_contra h
      have : top m + 1 ≤ 2 := by omega
      have := q_le_q.2 this
      rw [q_two] at this; omega
    set k := top m - 2 with hk
    have hk2 : top m = k + 2 := by omega
    rw [hk2] at ht1 ht2
    have ht3 : m < q (k + 3) := ht2
    obtain ⟨r2, r3, r4, r5, p0, p1, p01⟩ := qrels k
    set d := m - q (k + 2) with hd
    have hmd : m = q (k + 2) + d := by omega
    have hdQ : d < q (k + 1) := by omega
    have hX' : ∀ i ∈ X, k + 2 ≤ i := fun i hi => by have := hX i hi; omega
    have hX0 : k ∉ X := fun h => by have := hX' k h; omega
    have hX1 : k + 1 ∉ X := fun h => by have := hX' (k + 1) h; omega
    have ekeep : (fun a => decide (a ≤ m)) = fun a => decide (a ≤ q (k + 2) + d) := by
      rw [hmd]
    rw [ekeep]
    by_cases h3 : k + 3 ∈ X
    · rw [ite_eq_left h3]
      apply det_isolated_lab (q (k + 2)) (q_pos _) (by omega) (by simp)
      intro a ha _ ka
      simp only [decide_eq_true_eq] at ka
      simp only [EX, decide_eq_false_iff_not]
      intro hf
      obtain ⟨i, hi, hqi⟩ := isFibX_iff.1 hf
      have := q_win3 (k := k) (by omega) (by omega) hqi
      subst this; exact hi h3
    rw [ite_eq_right h3]
    by_cases hb : k + 4 ∉ X ∧ q (k + 1) ≤ 2 * d
    · rw [ite_eq_left hb, phase1_beta k d N X hdQ hb.2 (by omega) hX1 h3 hb.1,
        phase2 k d N (insert (k + 1) X) hdQ (by omega)
          (by simp only [Finset.mem_insert, not_or]; exact ⟨by omega, hX0⟩)
          (by simp only [Finset.mem_insert, not_or]; exact ⟨by omega, h3⟩),
        ih d _ N (by omega) (by omega)]
      · intro i hi
        have htd : top d ≤ k := by
          rcases Nat.eq_zero_or_pos d with h0 | h0
          · rw [h0]; simp [top]
          · exact top_lt h0 hdQ
        split_ifs at hi
        · simp only [Finset.mem_insert] at hi
          rcases hi with rfl | hi; omega; have := hX' i hi; omega
        · simp only [Finset.mem_insert] at hi
          rcases hi with rfl | rfl | hi; omega; omega; have := hX' i hi; omega
    · rw [ite_eq_right hb, phase1_nobeta k d N X hdQ (by omega) h3 (by
          by_cases h4 : k + 4 ∈ X
          · exact Or.inl h4
          · right; by_contra h'; exact hb ⟨h4, by omega⟩),
        phase2 k (q (k + 1) - 1 - d) N X (by omega) (by omega) hX0 h3,
        ih (q (k + 1) - 1 - d) _ N (by omega) (by omega)]
      intro i hi
      have htd : top (q (k + 1) - 1 - d) ≤ k := by
        rcases Nat.eq_zero_or_pos (q (k + 1) - 1 - d) with h0 | h0
        · rw [h0]; simp [top]
        · exact top_lt h0 (by omega)
      split_ifs at hi
      · have := hX' i hi; omega
      · simp only [Finset.mem_insert] at hi
        rcases hi with rfl | hi; omega; have := hX' i hi; omega

/-- The `n × n` Fibonacci-sum matrix: entry `(i, j)` (indices `1..n`) is `1` iff `i + j` is a
Fibonacci number. -/
noncomputable def fibSumMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => by
    classical exact if ∃ k, Nat.fib k = (i.val + 1) + (j.val + 1) then 1 else 0

lemma isFibX_empty_iff {s : ℕ} (hs : 2 ≤ s) : isFibX ∅ s ↔ ∃ k, Nat.fib k = s := by
  rw [isFibX_iff]
  constructor
  · rintro ⟨i, -, h⟩; exact ⟨i + 2, h⟩
  · rintro ⟨k, hk⟩
    have k3 : 3 ≤ k := by
      by_contra h
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
        simp [Nat.fib_two] at hk <;> omega
    exact ⟨k - 2, Finset.notMem_empty _, by unfold q; rw [show k - 2 + 2 = k by omega]; exact hk⟩

lemma fibSumMatrix_eq_Bm (n : ℕ) :
    fibSumMatrix n = Bm n (fun a => decide (a ≤ n)) (EX ∅) := by
  ext i j
  have hi : decide (i.val + 1 ≤ n) = true := by simp only [decide_eq_true_eq]; omega
  have hj : decide (j.val + 1 ≤ n) = true := by simp only [decide_eq_true_eq]; omega
  rw [Bm_kept i j hi hj]
  simp only [fibSumMatrix, of_apply, EX, decide_eq_true_eq]
  by_cases h : ∃ k, Nat.fib k = (i.val + 1) + (j.val + 1)
  · rw [ite_eq_left h, ite_eq_left ((isFibX_empty_iff (by omega)).2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((isFibX_empty_iff (by omega)).1 h'))]

/-- The signed value produced by the reduction: `fibDet n = det M_n`. -/
def fibDet (n : ℕ) : ℤ := fdetAux (n + 1) n ∅

/-- **Main theorem.** `det M_n` is computed by the explicit reduction `fdetAux`. -/
theorem det_fibSumMatrix (n : ℕ) : (fibSumMatrix n).det = fibDet n := by
  rw [fibSumMatrix_eq_Bm, fibDet]
  exact det_eq_fdetAux (n + 1) n ∅ n (Nat.lt_succ_self n) le_rfl (by simp)

lemma unit_mul_mem {u x : ℤ} (hu : u = 1 ∨ u = -1) (hx : x = -1 ∨ x = 0 ∨ x = 1) :
    u * x = -1 ∨ u * x = 0 ∨ u * x = 1 := by
  rcases hu with rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> norm_num

lemma neg_one_pow_unit (a : ℕ) : ((-1 : ℤ) ^ a = 1 ∨ (-1 : ℤ) ^ a = -1) := by
  rcases neg_one_pow_eq_or ℤ a with h | h <;> simp [h]

theorem fdetAux_mem : ∀ fuel m (X : Finset ℕ),
    fdetAux fuel m X = -1 ∨ fdetAux fuel m X = 0 ∨ fdetAux fuel m X = 1 := by
  intro fuel
  induction fuel with
  | zero => intro m X; simp [fdetAux]
  | succ fuel ih =>
    intro m X
    unfold fdetAux
    split_ifs <;> first
      | (norm_num; done)
      | (rw [mul_assoc]; apply unit_mul_mem (neg_one_pow_unit _)
         apply unit_mul_mem (neg_one_pow_unit _)
         apply unit_mul_mem (neg_one_pow_unit _); exact ih _ _)
      | (apply unit_mul_mem (neg_one_pow_unit _)
         apply unit_mul_mem (neg_one_pow_unit _); exact ih _ _)

/-- `det M_n ∈ {-1, 0, 1}` (the solved part of MathOverflow 513340; the accepted answer by
Philip Weiss proves the stronger total unimodularity).  Here it falls out of the reduction. -/
theorem det_fibSumMatrix_mem (n : ℕ) :
    (fibSumMatrix n).det = -1 ∨ (fibSumMatrix n).det = 0 ∨ (fibSumMatrix n).det = 1 := by
  rw [det_fibSumMatrix]; exact fdetAux_mem _ _ _

/-- The sign-free reduction deciding `det M_n ≠ 0`. -/
def nzAux : ℕ → ℕ → Finset ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, m, X =>
    if m = 0 then true
    else if m = 1 then decide (1 ∉ X)
    else if m = 2 then decide (2 ∉ X)
    else
      if top m - 2 + 3 ∈ X then false
      else if top m - 2 + 4 ∉ X ∧ q (top m - 2 + 1) ≤ 2 * (m - q (top m - 2 + 2)) then
        nzAux fuel (m - q (top m - 2 + 2))
          (if top m - 2 + 2 ∈ insert (top m - 2 + 1) X then insert (top m - 2 + 1) X
            else insert (top m - 2) (insert (top m - 2 + 1) X))
      else
        nzAux fuel (q (top m - 2 + 1) - 1 - (m - q (top m - 2 + 2)))
          (if top m - 2 + 2 ∈ X then X else insert (top m - 2) X)

theorem fdetAux_ne_zero_iff : ∀ fuel m (X : Finset ℕ), fdetAux fuel m X ≠ 0 ↔ nzAux fuel m X = true := by
  intro fuel
  induction fuel with
  | zero => intro m X; simp [fdetAux, nzAux]
  | succ fuel ih =>
    intro m X
    unfold fdetAux nzAux
    split_ifs <;> simp_all [ih]

/-- `fibNZ n = true` iff `det M_n ≠ 0`. -/
def fibNZ (n : ℕ) : Bool := nzAux (n + 1) n ∅

/-- **Characterization.** `det M_n ≠ 0` iff the sign-free reduction `fibNZ` accepts `n`. -/
theorem det_fibSumMatrix_ne_zero_iff (n : ℕ) : (fibSumMatrix n).det ≠ 0 ↔ fibNZ n = true := by
  rw [det_fibSumMatrix]; exact fdetAux_ne_zero_iff _ _ _

/-- The list of `n ≤ 120` with `det M_n ≠ 0` (MathOverflow 513340). -/
theorem nonzero_upto_120 :
    (List.range' 1 120).filter (fun n => fibNZ n) =
      [1, 2, 3, 5, 9, 14, 15, 23, 24, 25, 37, 39, 41, 60, 64, 66, 67, 97, 98, 103, 104, 107, 108,
        109] := by
  decide +kernel

theorem det_fibSumMatrix_nine : (fibSumMatrix 9).det = 1 := by
  rw [det_fibSumMatrix]; decide +kernel

end Kerr.FibonacciSumDeterminant
