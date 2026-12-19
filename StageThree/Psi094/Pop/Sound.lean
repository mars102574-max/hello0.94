import Psi094.Pop.Lanes
namespace Psi094.Pop
open Buthe.Opt.MidRange1e8.SieveSoundBase
open Buthe.Opt.Stage3MidRangeKernel
open Buthe.StageTwo.Opt.OSBridge

set_option autoImplicit false
set_option maxHeartbeats 600000

theorem carry_mod (d k w : ℕ) (hw : w < 2^(k*2^d)) :
    w ≡ digits d k w [MOD 2^k-1] := by
  induction d generalizing w with
  | zero =>
    simp only [pow_zero, mul_one] at hw
    rw [digits, Nat.mod_eq_of_lt hw]
  | succ d ih =>
    set b := 2^(k*2^d)
    have hb : 0 < b := by positivity
    have h1 : w / b < b := Nat.div_lt_of_lt_mul (by
      rw [pow_succ, ← mul_assoc, mul_two, pow_add] at hw
      exact hw)
    have hb1 : b ≡ 1 [MOD 2^k-1] := by
      unfold b
      rw [pow_mul]
      simpa only [one_pow] using (Nat.modEq_sub (Nat.one_le_two_pow (n := k))).pow (2^d)
    have h2 : b * (w/b) ≡ digits d k (w/b) [MOD 2^k-1] :=
      (hb1.mul_right (w/b)).trans (by rw [one_mul]; exact ih _ h1)
    have h3 := (ih _ (Nat.mod_lt w hb)).add h2
    rw [Nat.mod_add_div, digits_mod] at h3
    rw [digits, Nat.shiftRight_eq_div_pow]
    exact h3

theorem unit_digits (e w : ℕ) : digits e 1 w = bitCount (2^e) w := by
  induction e generalizing w with
  | zero =>
    rw [digits, ← popPow2_sound, popPow2, nat_land_one, pow_one]
  | succ e ih =>
    rw [digits, ih, ih, one_mul, pow_succ, mul_two]
    unfold bitCount
    rw [Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by rw [Nat.testBit_shiftRight]

theorem pop_eq (e w : ℕ) : pop e w = popPow2 e w := by
  rw [pop,packed_digits,unit_digits,popPow2_sound]

private theorem count_le (n w : ℕ) : bitCount n w ≤ n := by
  refine (Finset.sum_le_sum (s := Finset.range n)
    (f := fun i => if w.testBit i then 1 else 0) (g := fun _ => 1)
      (fun i _ => by split <;> simp)).trans ?_
  simp

theorem shortcut (d w : ℕ) (hd : d ≤ 11) :
    (pair 8 d (pair 4 (d+1) (pair 2 (d+2) (pair 1 (d+3) w)))) % 65535 =
      popPow2 (d+4) w := by
  set u := pair 8 d (pair 4 (d+1) (pair 2 (d+2) (pair 1 (d+3) w)))
  have h : u ≡ digits d 16 u [MOD 65535] := carry_mod d 16 u (pair_bound ..)
  have hu : digits d 16 u = bitCount (2^(d+4)) w := by
    exact (paired_sum d 8 _).trans ((paired_sum (d+1) 4 _).trans
      ((paired_sum (d+2) 2 _).trans ((paired_sum (d+3) 1 _).trans (unit_digits _ _))))
  rw [hu] at h
  have hl : bitCount (2^(d+4)) w < 65535 :=
    lt_of_le_of_lt (count_le _ _) (lt_of_le_of_lt
       (Nat.pow_le_pow_right (by decide : 0 < 2) (show d+4 ≤ 15 by omega)) (by decide))
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt hl] at h
  rw [popPow2_sound]
  exact h

theorem fast_eq (e w : ℕ) : fast e w = popPow2 e w := by
  unfold fast
  split
  · rename_i he
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at he
    obtain ⟨d, rfl⟩ : ∃ d, e = d+4 := ⟨e-4, by omega⟩
    exact shortcut d w (by omega)
  · exact pop_eq e w

#print axioms fast_eq
end Psi094.Pop
