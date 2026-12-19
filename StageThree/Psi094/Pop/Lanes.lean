import Psi094.Pop.Kernel
import Opt.MidRange1e8.SieveSoundBase

/-! Exact integer equality between the word operations and a sum of
    consecutive k-bit digits. There are no discarded carries. -/
namespace Psi094.Pop
open Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.MidRange1e8.SieveSoundBase

set_option autoImplicit false
set_option maxHeartbeats 450000

theorem mask_succ (k d : ℕ) :
    mask k (d+1) = mask k d ||| (mask k d <<< (2*k*2^d)) := by
  simp only [mask, nat_lor_eq_or, nat_shiftLeft_eq, nat_mul_eq,
    Nat.shiftLeft_eq (2*k) d]

private theorem concat (x y n : ℕ) (hx : x < 2^n) :
    x ||| (y <<< n) = x + 2^n*y := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm y, Nat.or_comm,
      ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm]

theorem mask_bound (k d : ℕ) : 2 * mask k d < 2^(2*k*2^d) := by
  induction d with
  | zero =>
    rw [mask, nat_sub_eq, nat_shiftLeft_mul, one_mul, pow_zero, mul_one,
        two_mul k, pow_add]
    have : 1 ≤ 2^k := Nat.one_le_two_pow
    have h := Nat.sub_add_cancel this
    nlinarith [sq_nonneg ((2:ℕ)^k-1)]
  | succ d ih =>
    rw [mask_succ, concat _ _ _ (by omega), pow_succ, ← mul_assoc, mul_two, pow_add]
    set m := 2^(2*k*2^d)
    have hp : 0 < m := by positivity
    have h' := Nat.mul_le_mul_left m (show 2*mask k d + 1 ≤ m from ih)
    nlinarith

private theorem and_high (w m n : ℕ) :
    w &&& (m <<< n) = ((w >>> n &&& m) <<< n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
      Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hi : n ≤ i
  · simp [hi, Nat.add_sub_of_le hi]
  · simp [show ¬ i ≥ n from hi]

private theorem and_mask (w k d : ℕ) :
    w &&& mask k (d+1) = (w &&& mask k d) +
      2^(2*k*2^d) * ((w >>> (2*k*2^d)) &&& mask k d) := by
  rw [mask_succ, Nat.and_or_distrib_left, and_high, concat]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by have := mask_bound k d; omega)

theorem pair_bound (k d w : ℕ) : pair k d w < 2^(2*k*2^d) := by
  simp only [pair,nat_add_eq,nat_land_eq_and,nat_shiftRight_eq]
  refine lt_of_le_of_lt (Nat.add_le_add Nat.and_le_right Nat.and_le_right) ?_
  rw [← two_mul]
  exact mask_bound k d

theorem pair_succ (k d w : ℕ) :
    pair k (d+1) w =
      pair k d w + 2^(2*k*2^d)*pair k d (w >>> (2*k*2^d)) := by
  simp only [pair,nat_add_eq,nat_land_eq_and,nat_shiftRight_eq,and_mask]
  rw [← Nat.shiftRight_add w k, ← Nat.shiftRight_add w (2*k*2^d), Nat.add_comm k (2*k*2^d)]
  ring

/-- Sum of 2^d consecutive k-bit digits, with zero padding as necessary. -/
def digits : ℕ → ℕ → ℕ → ℕ
  | 0, k, w => w % 2^k
  | d+1, k, w => digits d k w + digits d k (w >>> (k*2^d))

theorem digits_congr (d k v w : ℕ)
    (h : ∀ i < k*2^d, v.testBit i = w.testBit i) : digits d k v = digits d k w := by
  induction d generalizing v w with
  | zero =>
    simp only [digits]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < k
    · rw [h i (by simpa using hi)]
    · simp [hi]
  | succ d ih =>
    rw [digits, digits]
    rw [pow_succ, ← mul_assoc, mul_two] at h
    exact congrArg₂ Nat.add (ih _ _ (fun i hi => h i (by omega))) (ih _ _ (fun i hi => by
      rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,h _ (by omega)]))

theorem digits_mod (d k w : ℕ) :
    digits d k (w % 2^(k*2^d)) = digits d k w :=
  digits_congr _ _ _ _ fun i hi => by simp [Nat.testBit_mod_two_pow, hi]

theorem digits_concat (d k a b : ℕ) (ha : a < 2^(k*2^d)) :
    digits (d+1) k (a + 2^(k*2^d)*b) = digits d k a + digits d k b := by
  rw [digits, ← digits_mod d k (a + _), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt ha, zero_add]

theorem paired_sum (d k w : ℕ) :
    digits d (2*k) (pair k d w) = digits (d+1) k w := by
  induction d generalizing w with
  | zero =>
    rw [digits, digits, digits, digits, Nat.mod_eq_of_lt (by
      have h := pair_bound k 0 w
      simpa using h)]
    simp only [pair, mask, nat_add_eq, nat_land_eq_and, nat_sub_eq, nat_shiftLeft_mul,
      nat_shiftRight_eq, one_mul, pow_zero, mul_one, Nat.and_two_pow_sub_one_eq_mod]
  | succ d ih =>
    rw [pair_succ, digits_concat _ _ _ _ (pair_bound ..), ih, ih]
    conv_rhs => rw [digits]
    rw [show k * 2^(d+1) = 2*k*2^d by ring]

theorem packed_digits (d k w : ℕ) : packed d k w = digits d k w := by
  induction d generalizing k w with
  | zero =>
    rw [packed, digits, nat_land_eq_and,nat_sub_eq,nat_shiftLeft_mul,one_mul,
      Nat.and_two_pow_sub_one_eq_mod]
  | succ d ih => rw [packed, nat_mul_eq, ih, paired_sum]

#print axioms packed_digits
end Psi094.Pop
