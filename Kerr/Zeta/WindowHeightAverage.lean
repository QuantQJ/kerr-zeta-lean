import Mathlib

/-!
# Gaussian height windows for the Möbius Dirichlet polynomial

`P N t = Σ_{n=1}^N μ(n) n^{-(1/2+it)}`,  `W b N α = ∫ |P N t|² e^{-(t-α)²/4b} dt`.

* `window_identity`: `W = 2√(πb) Re Σ_{m,n} μ(m)μ(n)(mn)^{-1/2} e^{-b log²(m/n)} e^{iα log(n/m)}`.
* `height_average_identity`: `(1/√(4πH)) ∫ W(α) e^{-(α-T)²/4H} dα`
  `= 2√(πb) Re Σ μ(m)μ(n)(mn)^{-1/2} e^{-(b+H) log²(m/n)} e^{iT log(n/m)}`.
* `height_average_bound` (`N ≥ 1`, `H ≥ N²`): average `≤ 2√(πb)((1+log N) + (4/(e−1))(1+log N))`;
  off-diagonal via `|log(m/n)| ≥ |m−n|/N`, `(mn)^{-1/2} ≤ 1/m + 1/n`, geometric sum in `|m−n|`.
* `height_average_bound_crude` (any `H > 0`): average `≤ 2√(πb)((1+log N) + N² e^{-H/N²})`.
* `exceptional_heights` (Markov): weighted measure of `{W > L}` `≤ average / L`.
* `exceptional_heights_cut`: `N = ⌊e^{11/(10b)}⌋₊`, `H = N²`, `0 < b ≤ 1`: weighted measure of
  `{W > e^{c/b}}` `≤ 2√π (1 + 4/(e−1)) (1 + 11/(10b)) e^{-c/b}`.
-/

set_option autoImplicit false
noncomputable section
open Complex MeasureTheory
open scoped Real

namespace KerrWindow

lemma gauss_rewrite {c : ℝ} (hc : 0 < c) (ξ α t : ℝ) :
    cexp (I * ξ * t) * ((Real.exp (-(t - α) ^ 2 / (4 * c)) : ℝ) : ℂ)
      = cexp ((-1 / (4 * c) : ℂ) * (t : ℂ) ^ 2 + (I * ξ + α / (2 * c)) * t
          + (-(α : ℂ) ^ 2 / (4 * c))) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp
  ring

lemma re_neg_quarter {c : ℝ} (hc : 0 < c) : ((-1 / (4 * c) : ℂ)).re < 0 := by
  have : ((-1 / (4 * c) : ℂ)) = ((-1 / (4 * c) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]
  apply div_neg_of_neg_of_pos (by norm_num) (by positivity)

lemma integrable_gauss_mode {c : ℝ} (hc : 0 < c) (ξ α : ℝ) :
    Integrable (fun t : ℝ => cexp (I * ξ * t) * ((Real.exp (-(t - α) ^ 2 / (4 * c)) : ℝ) : ℂ)) := by
  simp_rw [gauss_rewrite hc]
  exact integrable_cexp_quadratic' (re_neg_quarter hc) _ _

lemma sqrt_four (c : ℝ) : Real.sqrt (4 * π * c) = 2 * Real.sqrt (π * c) := by
  rw [show 4 * π * c = 2 ^ 2 * (π * c) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

/-- Gaussian Fourier transform: `∫ e^{iξt} e^{-(t-α)²/4c} dt = 2√(πc) e^{-cξ²} e^{iξα}`. -/
lemma integral_gauss_mode {c : ℝ} (hc : 0 < c) (ξ α : ℝ) :
    ∫ t : ℝ, cexp (I * ξ * t) * ((Real.exp (-(t - α) ^ 2 / (4 * c)) : ℝ) : ℂ)
      = 2 * (Real.sqrt (π * c) : ℂ) * (Real.exp (-c * ξ ^ 2) : ℂ) * cexp (I * ξ * α) := by
  simp_rw [gauss_rewrite hc]
  rw [integral_cexp_quadratic (re_neg_quarter hc)]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have e : (π : ℂ) / -(-1 / (4 * c)) = ((4 * π * c : ℝ) : ℂ) := by
    push_cast; field_simp
  have hs : ((4 * π * c : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((2 * Real.sqrt (π * c) : ℝ) : ℂ) := by
    rw [← sqrt_four c, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf
  rw [e, hs, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  push_cast
  congr 2
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring


/-- `P N t = Σ_{n=1}^N μ(n) n^{-(1/2+it)}`. -/
def P (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-((1 / 2 : ℂ) + t * I))

/-- `W b N α = ∫ |P N t|² e^{-(t-α)²/4b} dt`. -/
def W (b : ℝ) (N : ℕ) (α : ℝ) : ℝ :=
  ∫ t : ℝ, ‖P N t‖ ^ 2 * Real.exp (-(t - α) ^ 2 / (4 * b))

lemma natCast_cpow_eq {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-((1 / 2 : ℂ) + t * I))
      = (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * cexp (-(I * Real.log n * t)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero hn0, Real.rpow_def_of_pos hnr, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log hnr.le]
  push_cast
  ring

/-- `|P|² = Σ_{m,n} μ(m)μ(n)(mn)^{-1/2} e^{it log(n/m)}`. -/
lemma normSq_P (N : ℕ) (t : ℝ) :
    ((‖P N t‖ ^ 2 : ℝ) : ℂ) = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.moebius m : ℂ) * (ArithmeticFunction.moebius n : ℂ)
        * ((((m : ℝ) * n) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
        * cexp (I * Real.log ((n : ℝ) / m) * t) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', P, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [natCast_cpow_eq hm1, natCast_cpow_eq hn1, map_mul, map_mul, ← Complex.exp_conj,
    Real.mul_rpow hmr.le hnr.le, Real.log_div hnr.ne' hmr.ne']
  simp only [Complex.conj_ofReal, map_neg, map_mul, Complex.conj_I, map_intCast]
  have : ∀ z w : ℂ, cexp z * cexp w = cexp (z + w) := fun z w => (Complex.exp_add z w).symm
  simp only [Complex.ofReal_sub, Complex.ofReal_mul]
  calc _ = (ArithmeticFunction.moebius m : ℂ) * (ArithmeticFunction.moebius n : ℂ)
        * (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
        * (cexp (-(I * Real.log m * t)) * cexp (-(-I * Real.log n * t))) := by ring
    _ = _ := by rw [this]; congr 2; ring


lemma log_div_sq_swap (x y : ℝ) : Real.log (x / y) ^ 2 = Real.log (y / x) ^ 2 := by
  rw [← inv_div, Real.log_inv, neg_sq]

/-- The Gaussian weight. -/
lemma integrable_term {b : ℝ} (hb : 0 < b) (α : ℝ) (m n : ℕ) (K : ℂ) :
    Integrable (fun t : ℝ => K * (cexp (I * Real.log ((n : ℝ) / m) * t)
      * ((Real.exp (-(t - α) ^ 2 / (4 * b)) : ℝ) : ℂ))) :=
  (integrable_gauss_mode hb _ α).const_mul K

/-- **Window identity.** -/
theorem window_identity {b : ℝ} (hb : 0 < b) (N : ℕ) (α : ℝ) :
    W b N α = 2 * Real.sqrt (π * b) *
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.moebius m : ℂ) * (ArithmeticFunction.moebius n : ℂ)
          * ((((m : ℝ) * n) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
          * ((Real.exp (-b * Real.log ((m : ℝ) / n) ^ 2) : ℝ) : ℂ)
          * cexp (I * α * Real.log ((n : ℝ) / m))).re := by
  have key : ∀ t : ℝ, ((‖P N t‖ ^ 2 * Real.exp (-(t - α) ^ 2 / (4 * b)) : ℝ) : ℂ)
      = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.moebius m : ℂ) * (ArithmeticFunction.moebius n : ℂ)
          * ((((m : ℝ) * n) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
          * (cexp (I * Real.log ((n : ℝ) / m) * t)
            * ((Real.exp (-(t - α) ^ 2 / (4 * b)) : ℝ) : ℂ)) := by
    intro t
    rw [Complex.ofReal_mul, normSq_P, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  calc W b N α = (∫ t : ℝ, ((‖P N t‖ ^ 2 * Real.exp (-(t - α) ^ 2 / (4 * b)) : ℝ) : ℂ)).re := by
        rw [integral_complex_ofReal, Complex.ofReal_re]; rfl
    _ = (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.moebius m : ℂ) * (ArithmeticFunction.moebius n : ℂ)
          * ((((m : ℝ) * n) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
          * ∫ t : ℝ, (cexp (I * Real.log ((n : ℝ) / m) * t)
            * ((Real.exp (-(t - α) ^ 2 / (4 * b)) : ℝ) : ℂ))).re := by
        simp_rw [key]
        rw [integral_finsetSum _ fun m _ =>
          integrable_finsetSum _ fun n _ => integrable_term hb α m n _]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [integral_finsetSum _ fun n _ => integrable_term hb α m n _]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [integral_const_mul]
    _ = _ := by
        simp_rw [integral_gauss_mode hb]
        rw [← Complex.re_ofReal_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [log_div_sq_swap (n : ℝ) m]
        push_cast
        ring_nf


/-- Integrability of a double sum of Gaussian modes. -/
lemma integrable_double_sum {c : ℝ} (hc : 0 < c) (T : ℝ) (N : ℕ) (A : ℕ → ℕ → ℂ) :
    Integrable (fun t : ℝ => ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      A m n * (cexp (I * Real.log ((n : ℝ) / m) * t)
        * ((Real.exp (-(t - T) ^ 2 / (4 * c)) : ℝ) : ℂ))) :=
  integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => integrable_term hc T m n _

/-- Integral of a double sum of Gaussian modes. -/
lemma integral_double_sum {c : ℝ} (hc : 0 < c) (T : ℝ) (N : ℕ) (A : ℕ → ℕ → ℂ) :
    ∫ t : ℝ, ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      A m n * (cexp (I * Real.log ((n : ℝ) / m) * t)
        * ((Real.exp (-(t - T) ^ 2 / (4 * c)) : ℝ) : ℂ))
      = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        A m n * (2 * (Real.sqrt (π * c) : ℂ) * (Real.exp (-c * Real.log ((n : ℝ) / m) ^ 2) : ℂ)
          * cexp (I * Real.log ((n : ℝ) / m) * T)) := by
  rw [integral_finsetSum _ fun m _ =>
    integrable_finsetSum _ fun n _ => integrable_term hc T m n _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ fun n _ => integrable_term hc T m n _]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul, integral_gauss_mode hc]

/-- The complex coefficient of the window expansion. -/
def A (b : ℝ) (m n : ℕ) : ℂ :=
  2 * (Real.sqrt (π * b) : ℂ) * ((ArithmeticFunction.moebius m : ℂ)
    * (ArithmeticFunction.moebius n : ℂ) * ((((m : ℝ) * n) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    * ((Real.exp (-b * Real.log ((m : ℝ) / n) ^ 2) : ℝ) : ℂ))

lemma W_mul_gauss {b : ℝ} (hb : 0 < b) (N : ℕ) (H T α : ℝ) :
    W b N α * Real.exp (-(α - T) ^ 2 / (4 * H))
      = (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        A b m n * (cexp (I * Real.log ((n : ℝ) / m) * α)
          * ((Real.exp (-(α - T) ^ 2 / (4 * H)) : ℝ) : ℂ))).re := by
  rw [window_identity hb, ← Complex.re_ofReal_mul, ← Complex.re_mul_ofReal]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold A
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring_nf

lemma integrable_W_mul_gauss {b H : ℝ} (hb : 0 < b) (hH : 0 < H) (N : ℕ) (T : ℝ) :
    Integrable (fun α : ℝ => W b N α * Real.exp (-(α - T) ^ 2 / (4 * H))) := by
  simp_rw [W_mul_gauss hb N H T]
  exact (integrable_double_sum hH T N (A b)).re

/-- **Height-average identity.** -/
theorem height_average_identity {b H : ℝ} (hb : 0 < b) (hH : 0 < H) (N : ℕ) (T : ℝ) :
    (1 / Real.sqrt (4 * π * H)) * ∫ α : ℝ, W b N α * Real.exp (-(α - T) ^ 2 / (4 * H))
      = 2 * Real.sqrt (π * b) *
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius m : ℂ) * (ArithmeticFunction.moebius n : ℂ)
            * ((((m : ℝ) * n) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
            * ((Real.exp (-(b + H) * Real.log ((m : ℝ) / n) ^ 2) : ℝ) : ℂ)
            * cexp (I * T * Real.log ((n : ℝ) / m))).re := by
  simp_rw [W_mul_gauss hb N H T]
  have hint := integrable_double_sum hH T N (A b)
  rw [show (fun α : ℝ => (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        A b m n * (cexp (I * Real.log ((n : ℝ) / m) * α)
          * ((Real.exp (-(α - T) ^ 2 / (4 * H)) : ℝ) : ℂ))).re)
      = fun α : ℝ => RCLike.re (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        A b m n * (cexp (I * Real.log ((n : ℝ) / m) * α)
          * ((Real.exp (-(α - T) ^ 2 / (4 * H)) : ℝ) : ℂ))) from rfl]
  rw [integral_re hint, RCLike.re_to_complex, integral_double_sum hH T N, sqrt_four H,
    ← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul]
  congr 1
  have hs : (0 : ℝ) < Real.sqrt (π * H) := Real.sqrt_pos.mpr (by positivity)
  have hs' : (Real.sqrt (π * H) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold A
  rw [log_div_sq_swap (n : ℝ) m]
  have he : Real.exp (-(b + H) * Real.log ((m : ℝ) / n) ^ 2)
      = Real.exp (-b * Real.log ((m : ℝ) / n) ^ 2) * Real.exp (-H * Real.log ((m : ℝ) / n) ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [he, Complex.ofReal_mul]
  push_cast
  field_simp


/-! ## Bounds -/

lemma geom_injOn_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (t : Finset ℕ) (f : ℕ → ℕ)
    (hf : Set.InjOn f t) : ∑ n ∈ t, r ^ f n ≤ (1 - r)⁻¹ := by
  rw [← Finset.sum_image hf]
  exact ((summable_geometric_of_lt_one h0 h1).sum_le_tsum _ (fun _ _ => pow_nonneg h0 _)).trans
    (tsum_geometric_of_lt_one h0 h1).le

/-- Off-diagonal geometric sum: `Σ_{n ∈ s, n ≠ m} r^{|m-n|} ≤ 2r/(1-r)`. -/
lemma offdiag_geom_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (s : Finset ℕ) (m : ℕ) :
    ∑ n ∈ s, (if m = n then 0 else r ^ Nat.dist m n) ≤ 2 * (r * (1 - r)⁻¹) := by
  have hpt : ∀ n, (if m = n then 0 else r ^ Nat.dist m n)
      = (if n < m then r * r ^ (m - n - 1) else 0) + (if m < n then r * r ^ (n - m - 1) else 0) := by
    intro n
    rcases lt_trichotomy n m with h | h | h
    · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega), add_zero, ← pow_succ',
        Nat.dist_comm, Nat.dist_eq_sub_of_le h.le]
      congr 1; omega
    · subst h; simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h, zero_add, ← pow_succ',
        Nat.dist_eq_sub_of_le h.le]
      congr 1; omega
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.mul_sum,
    ← Finset.mul_sum, two_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ h0
    apply geom_injOn_le h0 h1
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    simp only at hxy
    omega
  · apply mul_le_mul_of_nonneg_left _ h0
    apply geom_injOn_le h0 h1
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    simp only at hxy
    omega

/-- `(m − n)/N ≤ log(m/n)` for `1 ≤ n < m ≤ N`. -/
lemma log_ratio_ge {m n N : ℕ} (hn : 1 ≤ n) (hnm : n < m) (hmN : m ≤ N) :
    ((m : ℝ) - n) / N ≤ Real.log ((m : ℝ) / n) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hmr : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmn : (n : ℝ) < m := by exact_mod_cast hnm
  have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (div_pos hmr hnr))
  rw [inv_div, one_sub_div hmr.ne']
  exact div_le_div_of_nonneg_left (by linarith) hmr hmN'

/-- `(|m − n|/N)² ≤ log(m/n)²` for `m, n ∈ [1, N]`. -/
lemma dist_sq_le_log_sq {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmN : m ≤ N) (hnN : n ≤ N) :
    ((Nat.dist m n : ℝ) / N) ^ 2 ≤ Real.log ((m : ℝ) / n) ^ 2 := by
  have hN : (0 : ℝ) ≤ N := by positivity
  rcases lt_trichotomy n m with h | h | h
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h.le, Nat.cast_sub h.le]
    exact pow_le_pow_left₀ (div_nonneg (by
      have : (n : ℝ) ≤ m := by exact_mod_cast h.le
      linarith) hN) (log_ratio_ge hn h hmN) 2
  · subst h; simp
  · rw [Nat.dist_eq_sub_of_le h.le, Nat.cast_sub h.le, log_div_sq_swap]
    exact pow_le_pow_left₀ (div_nonneg (by
      have : (m : ℝ) ≤ n := by exact_mod_cast h.le
      linarith) hN) (log_ratio_ge hm h hnN) 2

/-- The real size of a summand: `k(m,n) e(m,n)`. -/
lemma norm_summand_le (b H T : ℝ) (m n : ℕ) :
    ‖(ArithmeticFunction.moebius m : ℂ) * (ArithmeticFunction.moebius n : ℂ)
        * ((((m : ℝ) * n) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
        * ((Real.exp (-(b + H) * Real.log ((m : ℝ) / n) ^ 2) : ℝ) : ℂ)
        * cexp (I * T * Real.log ((n : ℝ) / m))‖
      ≤ (((m : ℝ) * n) ^ (-(1 / 2 : ℝ))) * Real.exp (-(b + H) * Real.log ((m : ℝ) / n) ^ 2) := by
  have hk : (0 : ℝ) ≤ ((m : ℝ) * n) ^ (-(1 / 2 : ℝ)) := by positivity
  have h1 : |((ArithmeticFunction.moebius m : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast,
    Complex.norm_real, Complex.norm_real, Complex.norm_exp, Real.norm_of_nonneg hk,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hre : (I * T * Real.log ((n : ℝ) / m)).re = 0 := by simp
  rw [hre, Real.exp_zero, mul_one]
  have he := (Real.exp_pos (-(b + H) * Real.log ((m : ℝ) / n) ^ 2)).le
  calc |((ArithmeticFunction.moebius m : ℤ) : ℝ)| * |((ArithmeticFunction.moebius n : ℤ) : ℝ)|
        * ((m : ℝ) * n) ^ (-(1 / 2 : ℝ)) * Real.exp (-(b + H) * Real.log ((m : ℝ) / n) ^ 2)
      ≤ 1 * 1 * ((m : ℝ) * n) ^ (-(1 / 2 : ℝ)) * Real.exp (-(b + H) * Real.log ((m : ℝ) / n) ^ 2) := by
        gcongr
    _ = _ := by ring


lemma k_diag {n : ℕ} (hn : 1 ≤ n) : ((n : ℝ) * n) ^ (-(1 / 2 : ℝ)) = (n : ℝ)⁻¹ := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.mul_rpow hnr.le hnr.le, ← Real.rpow_add hnr]
  norm_num [Real.rpow_neg_one]

lemma k_le_inv_add_inv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((m : ℝ) * n) ^ (-(1 / 2 : ℝ)) ≤ (m : ℝ)⁻¹ + (n : ℝ)⁻¹ := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hmin : 0 < min (m : ℝ) n := lt_min hmr hnr
  rw [Real.rpow_neg (mul_pos hmr hnr).le, ← Real.sqrt_eq_rpow]
  have hs : min (m : ℝ) n ≤ Real.sqrt ((m : ℝ) * n) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hmin.le hmr.le
  calc (Real.sqrt ((m : ℝ) * n))⁻¹ ≤ (min (m : ℝ) n)⁻¹ := inv_anti₀ hmin hs
    _ ≤ _ := by
      rcases min_choice (m : ℝ) n with h | h <;> rw [h]
      · linarith [inv_pos.mpr hnr]
      · linarith [inv_pos.mpr hmr]

lemma e_offdiag_le {b H : ℝ} (hb : 0 < b) {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmN : m ≤ N) (hnN : n ≤ N) (hH : (N : ℝ) ^ 2 ≤ H) :
    Real.exp (-(b + H) * Real.log ((m : ℝ) / n) ^ 2) ≤ Real.exp (-1) ^ Nat.dist m n := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd := dist_sq_le_log_sq hm hn hmN hnN
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  set L := Real.log ((m : ℝ) / n) ^ 2
  set d : ℝ := (Nat.dist m n : ℝ)
  have hd1 : d ≤ d ^ 2 := by
    rcases Nat.eq_zero_or_pos (Nat.dist m n) with h | h
    · simp [d, h]
    · have : (1 : ℝ) ≤ d := by simp only [d]; exact_mod_cast h
      nlinarith
  have hL : 0 ≤ L := sq_nonneg _
  have h2 : d ^ 2 ≤ (N : ℝ) ^ 2 * L := by
    rw [div_pow] at hd
    rw [div_le_iff₀ (by positivity)] at hd
    linarith
  nlinarith

lemma e_offdiag_le_crude {b H : ℝ} (hb : 0 < b) (hH : 0 < H) {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmN : m ≤ N) (hnN : n ≤ N) (hmn : m ≠ n) :
    Real.exp (-(b + H) * Real.log ((m : ℝ) / n) ^ 2) ≤ Real.exp (-H / (N : ℝ) ^ 2) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd := dist_sq_le_log_sq hm hn hmN hnN
  rw [Real.exp_le_exp]
  set L := Real.log ((m : ℝ) / n) ^ 2
  have hd1 : (1 : ℝ) ≤ (Nat.dist m n : ℝ) := by
    have : 0 < Nat.dist m n := by
      rcases lt_or_gt_of_ne hmn with h | h
      · rw [Nat.dist_eq_sub_of_le h.le]; omega
      · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h.le]; omega
    exact_mod_cast this
  have h1 : 1 / (N : ℝ) ^ 2 ≤ L := by
    refine le_trans ?_ hd
    rw [div_pow, one_div]
    rw [div_eq_mul_inv]
    have : (1 : ℝ) ≤ (Nat.dist m n : ℝ) ^ 2 := by nlinarith
    have hi : (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
    nlinarith
  have hL : 0 ≤ L := sq_nonneg _
  have : H / (N : ℝ) ^ 2 ≤ H * L := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h1 hH.le
  have : 0 ≤ b * L := mul_nonneg hb.le hL
  rw [neg_div]
  nlinarith

lemma harmonic_real (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ ≤ 1 + Real.log N := by
  have := harmonic_le_one_add_log N
  simpa [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using this

/-- The averaged quantity is at most `2√(πb) Σ_{m,n} (mn)^{-1/2} e^{-(b+H) log²(m/n)}`. -/
lemma avg_le_sum {b H : ℝ} (hb : 0 < b) (hH : 0 < H) (N : ℕ) (T : ℝ) :
    (1 / Real.sqrt (4 * π * H)) * ∫ α : ℝ, W b N α * Real.exp (-(α - T) ^ 2 / (4 * H))
      ≤ 2 * Real.sqrt (π * b) * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (((m : ℝ) * n) ^ (-(1 / 2 : ℝ))) * Real.exp (-(b + H) * Real.log ((m : ℝ) / n) ^ 2) := by
  rw [height_average_identity hb hH]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_))
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => norm_summand_le b H T m n)

lemma r_ratio : Real.exp (-1) * (1 - Real.exp (-1))⁻¹ = 1 / (Real.exp 1 - 1) := by
  have h1 : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith
  have h2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h3 : (1 - Real.exp (-1)) ≠ 0 := by
    have : Real.exp (-1) < 1 := by simp
    linarith
  have h4 : Real.exp 1 - 1 ≠ 0 := by linarith
  field_simp
  nlinarith [h2]

/-- **Height-average bound** (refined off-diagonal, `H ≥ N²`):
the average is `≤ 2√(πb) ((1 + log N) + (4/(e−1)) (1 + log N))`. -/
theorem height_average_bound {b H : ℝ} (hb : 0 < b) {N : ℕ} (hN : 1 ≤ N)
    (hH : (N : ℝ) ^ 2 ≤ H) (T : ℝ) :
    (1 / Real.sqrt (4 * π * H)) * ∫ α : ℝ, W b N α * Real.exp (-(α - T) ^ 2 / (4 * H))
      ≤ 2 * Real.sqrt (π * b) *
        ((1 + Real.log N) + 4 / (Real.exp 1 - 1) * (1 + Real.log N)) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hHpos : 0 < H := by nlinarith
  refine (avg_le_sum hb hHpos N T).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  set r := Real.exp (-1) with hr
  have r0 : 0 ≤ r := (Real.exp_pos _).le
  have r1 : r < 1 := by simp [hr]
  let g : ℕ → ℕ → ℝ := fun m n => if m = n then 0 else r ^ Nat.dist m n
  have gsymm : ∀ m n, g m n = g n m := by
    intro m n; simp only [g, eq_comm, Nat.dist_comm]
  have g0 : ∀ m n, 0 ≤ g m n := by
    intro m n; simp only [g]; split_ifs <;> positivity
  have hpt : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N,
      (((m : ℝ) * n) ^ (-(1 / 2 : ℝ))) * Real.exp (-(b + H) * Real.log ((m : ℝ) / n) ^ 2)
        ≤ (if m = n then (n : ℝ)⁻¹ else 0) + ((m : ℝ)⁻¹ * g m n + (n : ℝ)⁻¹ * g m n) := by
    intro m hm n hn
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    by_cases hmn : m = n
    · subst hmn
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      rw [k_diag hm1, div_self hm0, Real.log_one]
      simp [g]
    · simp only [g, ite_eq_right hmn, zero_add]
      rw [← add_mul]
      exact mul_le_mul (k_le_inv_add_inv hm1 hn1) (e_offdiag_le hb hm1 hn1 hmN hnN hH)
        (Real.exp_pos _).le (by positivity)
  have hK : ∀ m, ∑ n ∈ Finset.Icc 1 N, g m n ≤ 2 * (r * (1 - r)⁻¹) :=
    fun m => offdiag_geom_le r0 r1 _ m
  have hinv0 : ∀ m : ℕ, (0 : ℝ) ≤ (m : ℝ)⁻¹ := fun m => by positivity
  have S1 : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ * g m n
      ≤ 2 * (r * (1 - r)⁻¹) * (1 + Real.log N) := by
    calc ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ * g m n
        = ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g m n := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ * (2 * (r * (1 - r)⁻¹)) :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hK m) (hinv0 m)
      _ = 2 * (r * (1 - r)⁻¹) * ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_real N) (by positivity)
  have S2 : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * g m n
      = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ * g m n := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by rw [gsymm]
  have S0 : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (if m = n then (n : ℝ)⁻¹ else 0)
      = ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_ite_eq]; simp [hm]
  have hrat : 2 * (r * (1 - r)⁻¹) * 2 = 4 / (Real.exp 1 - 1) := by
    rw [hr, r_ratio]; ring
  calc ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (((m : ℝ) * n) ^ (-(1 / 2 : ℝ))) * Real.exp (-(b + H) * Real.log ((m : ℝ) / n) ^ 2)
      ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ((if m = n then (n : ℝ)⁻¹ else 0) + ((m : ℝ)⁻¹ * g m n + (n : ℝ)⁻¹ * g m n)) :=
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hpt m hm n hn
    _ = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (if m = n then (n : ℝ)⁻¹ else 0)
        + (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ * g m n
          + ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ * g m n) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ (1 + Real.log N) + (2 * (r * (1 - r)⁻¹) * (1 + Real.log N)
          + 2 * (r * (1 - r)⁻¹) * (1 + Real.log N)) := by
        rw [S0, S2]
        exact add_le_add (harmonic_real N) (add_le_add S1 S1)
    _ = _ := by rw [← hrat]; ring


/-- **Height-average bound, crude off-diagonal form** (any `H > 0`): each off-diagonal term is
`≤ e^{-H/N²}` (from `|log(m/n)| ≥ 1/N`) and there are `≤ N²` of them. -/
theorem height_average_bound_crude {b H : ℝ} (hb : 0 < b) (hH : 0 < H) (N : ℕ) (T : ℝ) :
    (1 / Real.sqrt (4 * π * H)) * ∫ α : ℝ, W b N α * Real.exp (-(α - T) ^ 2 / (4 * H))
      ≤ 2 * Real.sqrt (π * b) *
        ((1 + Real.log N) + (N : ℝ) ^ 2 * Real.exp (-H / (N : ℝ) ^ 2)) := by
  refine (avg_le_sum hb hH N T).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hpt : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N,
      (((m : ℝ) * n) ^ (-(1 / 2 : ℝ))) * Real.exp (-(b + H) * Real.log ((m : ℝ) / n) ^ 2)
        ≤ (if m = n then (n : ℝ)⁻¹ else 0) + Real.exp (-H / (N : ℝ) ^ 2) := by
    intro m hm n hn
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    by_cases hmn : m = n
    · subst hmn
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      rw [k_diag hm1, div_self hm0, Real.log_one, ite_eq_left rfl]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Real.exp_zero, mul_one, le_add_iff_nonneg_right]
      exact (Real.exp_pos _).le
    · rw [ite_eq_right hmn, zero_add]
      have hk : ((m : ℝ) * n) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        apply Real.rpow_le_one_of_one_le_of_nonpos _ (by norm_num)
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        nlinarith
      calc (((m : ℝ) * n) ^ (-(1 / 2 : ℝ))) * Real.exp (-(b + H) * Real.log ((m : ℝ) / n) ^ 2)
          ≤ 1 * Real.exp (-H / (N : ℝ) ^ 2) :=
            mul_le_mul hk (e_offdiag_le_crude hb hH hm1 hn1 hmN hnN hmn) (Real.exp_pos _).le
              zero_le_one
        _ = _ := one_mul _
  calc ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (((m : ℝ) * n) ^ (-(1 / 2 : ℝ))) * Real.exp (-(b + H) * Real.log ((m : ℝ) / n) ^ 2)
      ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ((if m = n then (n : ℝ)⁻¹ else 0) + Real.exp (-H / (N : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hpt m hm n hn
    _ = ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ + (N : ℝ) ^ 2 * Real.exp (-H / (N : ℝ) ^ 2) := by
        simp only [Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.sum_ite_eq]; simp [hm]
        · simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
          ring
    _ ≤ _ := add_le_add_left (harmonic_real N) _

/-- The Gaussian weight is integrable. -/
lemma integrable_gauss {H : ℝ} (hH : 0 < H) (T : ℝ) :
    Integrable (fun α : ℝ => Real.exp (-(α - T) ^ 2 / (4 * H))) := by
  have h := (integrable_exp_neg_mul_sq (show 0 < 1 / (4 * H) by positivity)).comp_sub_right T
  refine h.congr (Filter.Eventually.of_forall fun α => ?_)
  show Real.exp (-(1 / (4 * H)) * (α - T) ^ 2) = _
  congr 1
  ring

lemma W_nonneg (b : ℝ) (N : ℕ) (α : ℝ) : 0 ≤ W b N α :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

lemma continuous_W {b : ℝ} (hb : 0 < b) (N : ℕ) : Continuous (W b N) := by
  rw [show W b N = fun α => _ from funext (window_identity hb N)]
  fun_prop

/-- **Exceptional heights (Markov).** The Gaussian-weighted measure of `{α : W b N α > L}`
is at most the Gaussian average of `W` divided by `L`. -/
theorem exceptional_heights {b H L : ℝ} (hb : 0 < b) (hH : 0 < H) (hL : 0 < L) (N : ℕ) (T : ℝ) :
    (1 / Real.sqrt (4 * π * H)) * ∫ α : ℝ,
        Set.indicator {α | L < W b N α} (fun α => Real.exp (-(α - T) ^ 2 / (4 * H))) α
      ≤ ((1 / Real.sqrt (4 * π * H)) *
          ∫ α : ℝ, W b N α * Real.exp (-(α - T) ^ 2 / (4 * H))) / L := by
  rw [mul_div_assoc, ← integral_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hmeas : MeasurableSet {α | L < W b N α} :=
    (isOpen_lt continuous_const (continuous_W hb N)).measurableSet
  apply integral_mono ((integrable_gauss hH T).indicator hmeas)
    ((integrable_W_mul_gauss hb hH N T).div_const L)
  intro α
  have hg := (Real.exp_pos (-(α - T) ^ 2 / (4 * H))).le
  by_cases h : L < W b N α
  · rw [Set.indicator_of_mem (show α ∈ {α | L < W b N α} from h), le_div_iff₀ hL]
    nlinarith
  · rw [Set.indicator_of_notMem (show α ∉ {α | L < W b N α} from h)]
    exact div_nonneg (mul_nonneg (W_nonneg b N α) hg) hL.le


/-- The cutoff `N = ⌊e^{11/(10b)}⌋₊` (as `FleetFiniteHeadRH.cut`). -/
def cut (b : ℝ) : ℕ := ⌊Real.exp (11 / (10 * b))⌋₊

lemma one_le_cut {b : ℝ} (hb : 0 < b) : 1 ≤ cut b := by
  unfold cut
  apply Nat.le_floor
  simpa using Real.one_le_exp (show 0 ≤ 11 / (10 * b) by positivity)

lemma log_cut_le {b : ℝ} (hb : 0 < b) : Real.log (cut b) ≤ 11 / (10 * b) := by
  have h1 : (0 : ℝ) < cut b := by exact_mod_cast one_le_cut hb
  calc Real.log (cut b) ≤ Real.log (Real.exp (11 / (10 * b))) :=
        Real.log_le_log h1 (Nat.floor_le (Real.exp_pos _).le)
    _ = _ := Real.log_exp _

/-- **Corollary.** With `N = ⌊e^{11/(10b)}⌋₊` and `H = N²`, for `0 < b ≤ 1` and every real `c, T`,
the Gaussian-weighted measure of heights `α` with `W b N α > e^{c/b}` is at most
`C(b) e^{-c/b}`, `C(b) = 2√π (1 + 4/(e−1)) (1 + 11/(10b))`. -/
theorem exceptional_heights_cut {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (c T : ℝ) :
    (1 / Real.sqrt (4 * π * ((cut b : ℝ) ^ 2))) * ∫ α : ℝ,
        Set.indicator {α | Real.exp (c / b) < W b (cut b) α}
          (fun α => Real.exp (-(α - T) ^ 2 / (4 * (cut b : ℝ) ^ 2))) α
      ≤ (2 * Real.sqrt π * (1 + 4 / (Real.exp 1 - 1)) * (1 + 11 / (10 * b)))
          * Real.exp (-(c / b)) := by
  have hN := one_le_cut hb
  have hNr : (1 : ℝ) ≤ cut b := by exact_mod_cast hN
  have hH : (0 : ℝ) < (cut b : ℝ) ^ 2 := by positivity
  have hlog0 : 0 ≤ Real.log (cut b) := Real.log_nonneg hNr
  have he1 : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith
  have hq : 0 ≤ 4 / (Real.exp 1 - 1) := div_nonneg (by norm_num) (by linarith)
  have hsq : Real.sqrt (π * b) ≤ Real.sqrt π :=
    Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
  refine (exceptional_heights hb hH (Real.exp_pos _) (cut b) T).trans ?_
  rw [div_eq_mul_inv, ← Real.exp_neg]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine (height_average_bound hb hN le_rfl T).trans ?_
  have hlog := log_cut_le hb
  have h1 : (1 + Real.log (cut b)) + 4 / (Real.exp 1 - 1) * (1 + Real.log (cut b))
      ≤ (1 + 4 / (Real.exp 1 - 1)) * (1 + 11 / (10 * b)) := by nlinarith
  calc 2 * Real.sqrt (π * b) * ((1 + Real.log (cut b)) + 4 / (Real.exp 1 - 1) * (1 + Real.log (cut b)))
      ≤ 2 * Real.sqrt π * ((1 + 4 / (Real.exp 1 - 1)) * (1 + 11 / (10 * b))) := by
        apply mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    _ = _ := by ring

end KerrWindow
