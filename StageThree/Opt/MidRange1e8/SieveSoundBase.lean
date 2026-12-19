import Opt.MidRange1e8.SieveKernel
import Opt.Stage3MidRangeEndToEnd

/-!
# Soundness Building Blocks for `Opt/MidRange1e8/SieveKernel.lean`

Public soundness lemmas for the `Stage3MidRangeKernel` primitives reused in the `10^8`
chunked bitmask block sieve:
- `popPow2_sound`, `buildSegCompMask_testBit`, `buildAllOddMaskAux_testBit`,
  `odd_prime_iff_no_odd_dvd`, `smallCompMask16384_prime`,
- `logStep40_sound`, `nextLog40_sound`, `sq_check_up_sound`, `sq_check_dn_sound`,
  `psiBoundOn_of_block_bounds`, `testBit_two_pow_sub_one_sub`.
-/

namespace Buthe.Opt.MidRange1e8.SieveSoundBase

open Buthe ArithmeticFunction
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.Stage3MidRangeKernel
open Buthe.Opt.MidRange1e8.SieveKernel

set_option maxRecDepth 262144
set_option maxHeartbeats 400000

abbrev Q40R : ℝ := (Q40N : ℝ)

theorem Q40R_pos : (0 : ℝ) < Q40R := by unfold Q40R Q40N; norm_num
theorem Q40R_eq : Q40R = (2 : ℝ) ^ 40 := by unfold Q40R Q40N; norm_num

theorem nat_land_eq_and (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem nat_lor_eq_or (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem nat_shiftLeft_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem nat_shiftRight_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nat_land_one (n : ℕ) : Nat.land n 1 = n % 2 := by
  rw [nat_land_eq_and, Nat.and_one_is_mod]

/-! ### 1. Exact SWAR Popcount & `popPow2_sound` -/

def bitCount (k w : ℕ) : ℕ :=
  (Finset.range k).sum fun j => if w.testBit j then 1 else 0

private def swar1 (b : ℕ) : ℕ := (b &&& 85) + ((b >>> 1) &&& 85)
private def swar2 (b : ℕ) : ℕ := let s1 := swar1 b; (s1 &&& 51) + ((s1 >>> 2) &&& 51)
private def swar3 (b : ℕ) : ℕ := let s2 := swar2 b; (s2 + (s2 >>> 4)) &&& 15

private def bitCount8 (b : ℕ) : ℕ :=
  (if b.testBit 0 then 1 else 0) + (if b.testBit 1 then 1 else 0) +
  (if b.testBit 2 then 1 else 0) + (if b.testBit 3 then 1 else 0) +
  (if b.testBit 4 then 1 else 0) + (if b.testBit 5 then 1 else 0) +
  (if b.testBit 6 then 1 else 0) + (if b.testBit 7 then 1 else 0)

private theorem bitCount8_eq_bitCount (b : ℕ) : bitCount8 b = bitCount 8 b := by
  unfold bitCount8 bitCount
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

private theorem swar_byte_spec :
    ∀ b : Fin 256,
      swar1 b.val ≤ 170 ∧ swar2 b.val ≤ 68 ∧
      swar2 b.val % 16 ≤ 4 ∧
      swar3 b.val = bitCount8 b.val ∧ swar3 b.val ≤ 8 := by decide

theorem testBit_add_mul_pow2 {a b k i : ℕ} (ha : a < 2 ^ k) :
    (a + 2 ^ k * b).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  by_cases hik : i < k
  · simp only [hik, ite_true]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' hik.le]
    have hdiv : (a + 2 ^ k * b) / 2 ^ i = a / 2 ^ i + 2 ^ (k - i) * b := by
      rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
    have h2 : 2 ∣ 2 ^ (k - i) := ⟨2 ^ (k - i - 1), by
      have : k - i = (k - i - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']⟩
    rw [hdiv, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd h2]; simp
  · simp only [hik, ite_false]
    have hki : k ≤ i := by omega
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← pow_add, Nat.add_sub_cancel' hki]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem land_split_pow2 {a b c d k : ℕ} (ha : a < 2 ^ k) (hc : c < 2 ^ k) :
    (a + 2 ^ k * b) &&& (c + 2 ^ k * d) = (a &&& c) + 2 ^ k * (b &&& d) := by
  have hac : a &&& c < 2 ^ k := Nat.lt_of_le_of_lt Nat.and_le_left ha
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, testBit_add_mul_pow2 ha, testBit_add_mul_pow2 hc, testBit_add_mul_pow2 hac]
  split_ifs <;> rw [Nat.testBit_and]

private theorem shiftRight_land_split_byte {a b m M s : ℕ}
    (ha : a < 256) (hs : s < 8) (hm : m < 2 ^ (8 - s)) :
    ((a + 256 * b) >>> s) &&& (m + 256 * M) =
      ((a >>> s) &&& m) + 256 * ((b >>> s) &&& M) := by
  have hm256 : m < 256 := lt_of_lt_of_le hm
    (show 2 ^ (8 - s) ≤ 2 ^ 8 from Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlhs256 : (a >>> s) &&& m < 256 := Nat.lt_of_le_of_lt Nat.and_le_right hm256
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show (256 : ℕ) = 2 ^ 8 by norm_num,
    testBit_add_mul_pow2 (k := 8) ha, testBit_add_mul_pow2 (k := 8) hm256,
    testBit_add_mul_pow2 (k := 8) hlhs256]
  by_cases hi : i < 8
  · simp only [hi, ite_true]
    by_cases his : s + i < 8
    · simp only [his, ite_true, Nat.testBit_and, Nat.testBit_shiftRight]
    · have hmF : m.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp only [his, ite_false, Nat.testBit_and, hmF, Bool.and_false]
  · have his : ¬ (s + i < 8) := by omega
    simp only [hi, his, ite_false, Nat.testBit_and, Nat.testBit_shiftRight]
    congr 2; omega

private theorem shiftRight4_add_land15_split_byte {a b B : ℕ}
    (ha : a ≤ 68) (hb : b % 16 ≤ 4) :
    ((a + 256 * b) + ((a + 256 * b) >>> 4)) &&& (15 + 256 * B) =
      ((a + (a >>> 4)) &&& 15) + 256 * ((b + (b >>> 4)) &&& B) := by
  have hsh : (a + 256 * b) >>> 4 = (a / 16 + 16 * (b % 16)) + 256 * (b >>> 4) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show (2 ^ 4 : ℕ) = 16 by norm_num]; omega
  have hsum : (a + 256 * b) + ((a + 256 * b) >>> 4) =
      (a + a / 16 + 16 * (b % 16)) + 256 * (b + (b >>> 4)) := by rw [hsh]; ring
  rw [hsum, show (256 : ℕ) = 2 ^ 8 by norm_num,
    land_split_pow2 (k := 8) (by omega) (by omega : 15 < 2 ^ 8)]
  congr 1
  rw [show (15 : ℕ) = 2 ^ 4 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, show (2 ^ 4 : ℕ) = 16 by norm_num]; omega

private theorem bitCount_add {k m w : ℕ} :
    bitCount (k + m) w = bitCount k w + bitCount m (w >>> k) := by
  unfold bitCount; rw [Finset.sum_range_add]; congr 1
  refine Finset.sum_congr rfl fun j _ => by rw [Nat.testBit_shiftRight]

private theorem bitCount_mod_two_pow {k m w : ℕ} (h : k ≤ m) :
    bitCount k (w &&& (2 ^ m - 1)) = bitCount k w := by
  unfold bitCount; refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j < m := lt_of_lt_of_le (Finset.mem_range.mp hj) h
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]; simp [hjm]

private theorem bitCount_land_two_pow_sub_one {k m w : ℕ} (h : m ≤ k) :
    bitCount k (w &&& (2 ^ m - 1)) = bitCount m w := by
  rw [show k = m + (k - m) by omega, bitCount_add, bitCount_mod_two_pow le_rfl]
  have hzero : bitCount (k - m) ((w &&& (2 ^ m - 1)) >>> m) = 0 := by
    unfold bitCount; refine Finset.sum_eq_zero fun j _ => ?_
    rw [Nat.testBit_shiftRight, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
    have : ¬ (m + j < m) := by omega
    simp [this]
  omega

private theorem pop32_sound (w : ℕ) : pop32 w = bitCount 32 w := by
  unfold pop32
  simp only [nat_land_eq_and, nat_add_eq, nat_mul_eq, nat_shiftRight_eq]
  set w0 := w &&& 4294967295
  have hw0_lt : w0 < 2 ^ 32 := by
    have : w0 = w % 2 ^ 32 := by
      dsimp only [w0]; rw [show (4294967295 : ℕ) = 2 ^ 32 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
    rw [this]; exact Nat.mod_lt w (by norm_num)
  set b0 := w0 % 256; set b1 := (w0 / 256) % 256
  set b2 := (w0 / 65536) % 256; set b3 := (w0 / 16777216) % 256
  have hb0 : b0 < 256 := Nat.mod_lt _ (by omega)
  have hb1 : b1 < 256 := Nat.mod_lt _ (by omega)
  have hb2 : b2 < 256 := Nat.mod_lt _ (by omega)
  have hb3 : b3 < 256 := Nat.mod_lt _ (by omega)
  have hw0_eq : w0 = b0 + 256 * (b1 + 256 * (b2 + 256 * b3)) := by
    have h0 := Nat.div_add_mod w0 256
    have h1 := Nat.div_add_mod (w0 / 256) 256
    have h2 := Nat.div_add_mod (w0 / 65536) 256
    have hd1 : (w0 / 256) / 256 = w0 / 65536 := by rw [Nat.div_div_eq_div_mul]
    have hd2 : (w0 / 65536) / 256 = w0 / 16777216 := by rw [Nat.div_div_eq_div_mul]
    have hb3eq : b3 = w0 / 16777216 := Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by
      have : 2 ^ 32 = 16777216 * 256 := by norm_num
      linarith only [hw0_lt, this]))
    dsimp only [b0, b1, b2]; rw [hd1] at h1; rw [hd2] at h2; rw [hb3eq]; linarith only [h0, h1, h2]
  have hsp0 := swar_byte_spec ⟨b0, hb0⟩; have hsp1 := swar_byte_spec ⟨b1, hb1⟩
  have hsp2 := swar_byte_spec ⟨b2, hb2⟩; have hsp3 := swar_byte_spec ⟨b3, hb3⟩
  dsimp only at hsp0 hsp1 hsp2 hsp3
  have hw1 : (w0 &&& 1431655765) + ((w0 >>> 1) &&& 1431655765) =
      swar1 b0 + 256 * (swar1 b1 + 256 * (swar1 b2 + 256 * swar1 b3)) := by
    rw [hw0_eq, show (1431655765 : ℕ) = 85 + 256 * (85 + 256 * (85 + 256 * 85)) by norm_num]
    have hL : (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) &&&
          (85 + 256 * (85 + 256 * (85 + 256 * 85))) =
        (b0 &&& 85) + 256 * ((b1 &&& 85) + 256 * ((b2 &&& 85) + 256 * (b3 &&& 85))) := by
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num, land_split_pow2 (k := 8) hb0 (by norm_num),
        land_split_pow2 (k := 8) hb1 (by norm_num), land_split_pow2 (k := 8) hb2 (by norm_num)]
    have hR : ((b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) >>> 1) &&&
          (85 + 256 * (85 + 256 * (85 + 256 * 85))) =
        ((b0 >>> 1) &&& 85) + 256 * (((b1 >>> 1) &&& 85) + 256 * (((b2 >>> 1) &&& 85) + 256 * ((b3 >>> 1) &&& 85))) := by
      rw [shiftRight_land_split_byte hb0 (by norm_num) (by norm_num),
        shiftRight_land_split_byte hb1 (by norm_num) (by norm_num),
        shiftRight_land_split_byte hb2 (by norm_num) (by norm_num)]
    rw [hL, hR]; unfold swar1; ring
  set w1 := (w0 &&& 1431655765) + ((w0 >>> 1) &&& 1431655765)
  have hw2 : (w1 &&& 858993459) + ((w1 >>> 2) &&& 858993459) =
      swar2 b0 + 256 * (swar2 b1 + 256 * (swar2 b2 + 256 * swar2 b3)) := by
    have hs0 : swar1 b0 < 256 := Nat.lt_of_le_of_lt hsp0.1 (by norm_num)
    have hs1 : swar1 b1 < 256 := Nat.lt_of_le_of_lt hsp1.1 (by norm_num)
    have hs2 : swar1 b2 < 256 := Nat.lt_of_le_of_lt hsp2.1 (by norm_num)
    rw [hw1, show (858993459 : ℕ) = 51 + 256 * (51 + 256 * (51 + 256 * 51)) by norm_num]
    have hL : (swar1 b0 + 256 * (swar1 b1 + 256 * (swar1 b2 + 256 * swar1 b3))) &&&
          (51 + 256 * (51 + 256 * (51 + 256 * 51))) =
        (swar1 b0 &&& 51) + 256 * ((swar1 b1 &&& 51) + 256 * ((swar1 b2 &&& 51) + 256 * (swar1 b3 &&& 51))) := by
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num, land_split_pow2 (k := 8) hs0 (by norm_num),
        land_split_pow2 (k := 8) hs1 (by norm_num), land_split_pow2 (k := 8) hs2 (by norm_num)]
    have hR : ((swar1 b0 + 256 * (swar1 b1 + 256 * (swar1 b2 + 256 * swar1 b3))) >>> 2) &&&
          (51 + 256 * (51 + 256 * (51 + 256 * 51))) =
        ((swar1 b0 >>> 2) &&& 51) + 256 * (((swar1 b1 >>> 2) &&& 51) + 256 * (((swar1 b2 >>> 2) &&& 51) + 256 * ((swar1 b3 >>> 2) &&& 51))) := by
      rw [shiftRight_land_split_byte hs0 (by norm_num) (by norm_num),
        shiftRight_land_split_byte hs1 (by norm_num) (by norm_num),
        shiftRight_land_split_byte hs2 (by norm_num) (by norm_num)]
    rw [hL, hR]; unfold swar2; ring
  set w2 := (w1 &&& 858993459) + ((w1 >>> 2) &&& 858993459)
  have hw3 : (w2 + (w2 >>> 4)) &&& 252645135 =
      swar3 b0 + 256 * (swar3 b1 + 256 * (swar3 b2 + 256 * swar3 b3)) := by
    rw [hw2, show (252645135 : ℕ) = 15 + 256 * (15 + 256 * (15 + 256 * 15)) by norm_num]
    have hmod1 : (swar2 b1 + 256 * (swar2 b2 + 256 * swar2 b3)) % 16 ≤ 4 := by
      rw [show (256 : ℕ) = 16 * 16 by norm_num, Nat.mul_assoc, Nat.add_mul_mod_self_left]; exact hsp1.2.2.1
    have hmod2 : (swar2 b2 + 256 * swar2 b3) % 16 ≤ 4 := by
      rw [show (256 : ℕ) = 16 * 16 by norm_num, Nat.mul_assoc, Nat.add_mul_mod_self_left]; exact hsp2.2.2.1
    rw [shiftRight4_add_land15_split_byte hsp0.2.1 hmod1,
      shiftRight4_add_land15_split_byte hsp1.2.1 hmod2,
      shiftRight4_add_land15_split_byte hsp2.2.1 hsp3.2.2.1]; rfl
  set w3 := (w2 + (w2 >>> 4)) &&& 252645135
  have hfinal : ((w3 * 16843009) >>> 24) &&& 63 = swar3 b0 + swar3 b1 + swar3 b2 + swar3 b3 := by
    rw [hw3, show (63 : ℕ) = 2 ^ 6 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, show (2 ^ 24 : ℕ) = 16777216 by norm_num, show (2 ^ 6 : ℕ) = 64 by norm_num]
    have hc0 := hsp0.2.2.2.2; have hc1 := hsp1.2.2.2.2; have hc2 := hsp2.2.2.2.2; have hc3 := hsp3.2.2.2.2
    have hpoly : (swar3 b0 + 256 * (swar3 b1 + 256 * (swar3 b2 + 256 * swar3 b3))) * 16843009 =
        (swar3 b0 + 256 * (swar3 b0 + swar3 b1) + 65536 * (swar3 b0 + swar3 b1 + swar3 b2)) +
        16777216 * ((swar3 b0 + swar3 b1 + swar3 b2 + swar3 b3) +
          64 * (4 * (swar3 b1 + swar3 b2 + swar3 b3 + 256 * (swar3 b2 + swar3 b3 + 256 * swar3 b3)))) := by ring
    rw [hpoly, Nat.add_mul_div_left _ _ (by norm_num : 0 < 16777216),
      Nat.div_eq_of_lt (by linarith only [hc0, hc1, hc2]), Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by linarith only [hc0, hc1, hc2, hc3])]
  rw [hfinal, hsp0.2.2.2.1, hsp1.2.2.2.1, hsp2.2.2.2.1, hsp3.2.2.2.1,
    bitCount8_eq_bitCount, bitCount8_eq_bitCount, bitCount8_eq_bitCount, bitCount8_eq_bitCount]
  have hbc32 : bitCount 32 w = bitCount 32 w0 := by
    dsimp only [w0]; rw [show (4294967295 : ℕ) = 2 ^ 32 - 1 by norm_num, bitCount_mod_two_pow le_rfl]
  rw [hbc32, show (32 : ℕ) = 8 + (8 + (8 + 8)) by norm_num, bitCount_add, bitCount_add, bitCount_add]
  have h0 : bitCount 8 w0 = bitCount 8 b0 := by
    rw [show b0 = w0 &&& (2 ^ 8 - 1) by dsimp only [b0]; rw [Nat.and_two_pow_sub_one_eq_mod], bitCount_mod_two_pow le_rfl]
  have h1 : bitCount 8 (w0 >>> 8) = bitCount 8 b1 := by
    rw [show b1 = (w0 >>> 8) &&& (2 ^ 8 - 1) by dsimp only [b1]; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow], bitCount_mod_two_pow le_rfl]
  have h2 : bitCount 8 ((w0 >>> 8) >>> 8) = bitCount 8 b2 := by
    have : b2 = ((w0 >>> 8) >>> 8) &&& (2 ^ 8 - 1) := by
      dsimp only [b2]; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        show (2 ^ 8 : ℕ) = 256 by norm_num, Nat.div_div_eq_div_mul]
    rw [this, bitCount_mod_two_pow le_rfl]
  have h3 : bitCount 8 (((w0 >>> 8) >>> 8) >>> 8) = bitCount 8 b3 := by
    have : b3 = (((w0 >>> 8) >>> 8) >>> 8) &&& (2 ^ 8 - 1) := by
      dsimp only [b3]; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_eq_div_pow, show (2 ^ 8 : ℕ) = 256 by norm_num, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    rw [this, bitCount_mod_two_pow le_rfl]
  rw [h0, h1, h2, h3]; ring

theorem popPow2_sound : ∀ (e w : ℕ), popPow2 e w = bitCount (2 ^ e) w
  | 0, w => by
    unfold popPow2 bitCount; simp only [pow_zero, Finset.range_one, Finset.sum_singleton]
    rw [nat_land_one, Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one w with h | h <;> simp [h]
  | n + 1, w => by
    unfold popPow2
    by_cases h4 : n ≤ 4
    · simp only [Nat.ble_eq.mpr h4, ite_true]
      have hbits : Nat.shiftLeft 1 (Nat.add n 1) = 2 ^ (n + 1) := by rw [nat_add_eq, nat_shiftLeft_mul, one_mul]
      have hmask : Nat.sub (Nat.shiftLeft 1 (2 ^ (n + 1))) 1 = 2 ^ (2 ^ (n + 1)) - 1 := by
        rw [nat_sub_eq, nat_shiftLeft_mul, one_mul]
      have hle32 : 2 ^ (n + 1) ≤ 32 := (Nat.pow_le_pow_right (by norm_num) (by omega : n + 1 ≤ 5)).trans (by norm_num)
      rw [hbits, hmask, pop32_sound, nat_land_eq_and, bitCount_land_two_pow_sub_one hle32]
    · have hf : Nat.ble n 4 = false := Bool.eq_false_iff.mpr fun hc => h4 (Nat.le_of_ble_eq_true hc)
      simp only [hf, Bool.false_eq_true, ite_false]
      rw [nat_add_eq, popPow2_sound n, popPow2_sound n]
      have hhalf : Nat.shiftLeft 1 n = 2 ^ n := by rw [nat_shiftLeft_mul, one_mul]
      have hmask : Nat.sub (Nat.shiftLeft 1 (2 ^ n)) 1 = 2 ^ (2 ^ n) - 1 := by
        rw [nat_sub_eq, nat_shiftLeft_mul, one_mul]
      rw [hhalf, hmask, nat_land_eq_and, nat_shiftRight_eq, bitCount_mod_two_pow le_rfl,
        show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by rw [pow_succ]; ring, bitCount_add]

theorem testBit_two_pow_sub_one_sub :
    ∀ (k x j : ℕ), x < 2 ^ k → j < k → ((2 ^ k - 1) - x).testBit j = !x.testBit j
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, x, j, hx, hj => by
    have hdivLt : x / 2 < 2 ^ k := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hx)
    have hpow : 2 ^ (k + 1) - 1 = 1 + 2 * (2 ^ k - 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ']; omega
    have hsplit : (2 ^ (k + 1) - 1) - x = (1 - x % 2) + 2 * ((2 ^ k - 1) - x / 2) := by
      have hx2 := Nat.div_add_mod x 2; have hxm : x % 2 < 2 := Nat.mod_lt x (by omega); omega
    rw [hsplit, show 2 * ((2 ^ k - 1) - x / 2) = 2 ^ 1 * ((2 ^ k - 1) - x / 2) by ring,
      testBit_add_mul_pow2 (by omega : 1 - x % 2 < 2 ^ 1)]
    cases j with
    | zero =>
      simp only [Nat.zero_lt_one, ite_true, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    | succ j' =>
      have hnot : ¬ (j' + 1 < 1) := by omega
      simp only [hnot, ite_false, Nat.add_sub_cancel]
      rw [testBit_two_pow_sub_one_sub k (x / 2) j' hdivLt (by omega), Nat.testBit_succ]

/-! ### 2. Geometric-Series Odd-Multiple Bitmask Sieve Soundness -/

private theorem geoMask_spec {d : ℕ} (hd : 0 < d) :
    ∀ cnt : ℕ,
      let g := ((2 ^ (cnt * d) - 1) / (2 ^ d - 1))
      g * (2 ^ d - 1) = 2 ^ (cnt * d) - 1 ∧
      ∀ j : ℕ, g.testBit j = decide (j < cnt * d ∧ j % d = 0)
  | 0 => by
    simp only [Nat.zero_mul, pow_zero, Nat.sub_self, Nat.zero_div, Nat.zero_mul, Nat.zero_testBit,
      Nat.not_lt_zero, false_and, decide_false, and_self, implies_true]
  | cnt + 1 => by
    obtain ⟨hmul, hbit⟩ := geoMask_spec hd cnt
    set g := (2 ^ (cnt * d) - 1) / (2 ^ d - 1)
    have h2dPos : 0 < 2 ^ d - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hd.ne')
    have h1le : 1 ≤ 2 ^ (cnt * d) := Nat.one_le_two_pow
    have h1leD : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have halg : 2 ^ ((cnt + 1) * d) - 1 = (g * 2 ^ d + 1) * (2 ^ d - 1) := by
      have hpow : 2 ^ ((cnt + 1) * d) = 2 ^ (cnt * d) * 2 ^ d := by
        rw [Nat.add_mul, Nat.one_mul, pow_add]
      have hmul' : g * (2 ^ d - 1) + 1 = 2 ^ (cnt * d) := by omega
      have hsub : (g * 2 ^ d + 1) * (2 ^ d - 1) = g * (2 ^ d - 1) * 2 ^ d + (2 ^ d - 1) := by ring
      rw [hsub, hpow]
      have hmul2 : g * (2 ^ d - 1) * 2 ^ d + 2 ^ d = 2 ^ (cnt * d) * 2 ^ d := by
        calc g * (2 ^ d - 1) * 2 ^ d + 2 ^ d = (g * (2 ^ d - 1) + 1) * 2 ^ d := by ring
          _ = 2 ^ (cnt * d) * 2 ^ d := by rw [hmul']
      omega
    have hdiv : (2 ^ ((cnt + 1) * d) - 1) / (2 ^ d - 1) = g * 2 ^ d + 1 := by
      rw [halg, Nat.mul_div_cancel _ h2dPos]
    refine ⟨by rw [hdiv, ← halg], fun j => ?_⟩
    rw [hdiv, Nat.add_comm, Nat.mul_comm, testBit_add_mul_pow2 (Nat.one_lt_two_pow hd.ne')]
    by_cases hjd : j < d
    · simp only [hjd, ite_true]
      by_cases hj0 : j = 0
      · subst hj0; simp [Nat.mul_pos (Nat.succ_pos _) hd]
      · have htb : (1 : ℕ).testBit j = false :=
          Bool.eq_false_iff.mpr (Nat.testBit_one_eq_true_iff_self_eq_zero.not.mpr hj0)
        have hmod : j % d ≠ 0 := by rw [Nat.mod_eq_of_lt hjd]; exact hj0
        simp [htb, hmod]
    · simp only [hjd, ite_false, hbit]; congr 1
      have hge : d ≤ j := by omega
      have hmodEq : (j - d) % d = j % d := by
        conv_rhs => rw [← Nat.sub_add_cancel hge]
        rw [Nat.add_mod_right]
      have hltEq : j - d < cnt * d ↔ j < (cnt + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
      simp only [hmodEq, hltEq]

theorem oddMultMaskSeg_testBit {segStart mBits d j : ℕ}
    (hEven : segStart % 2 = 0) (hd3 : 3 ≤ d) (hdOdd : d % 2 = 1) (hj : j < mBits) :
    (oddMultMaskSeg segStart mBits d).testBit j = true ↔
      d * d ≤ segStart + 2 * j + 1 ∧ d ∣ (segStart + 2 * j + 1) := by
  unfold oddMultMaskSeg
  have hdLt3 : Nat.blt d 3 = false := Bool.eq_false_iff.mpr fun h => by have := Nat.blt_eq.mp h; omega
  have hdLand : Nat.beq (Nat.land d 1) 0 = false := by rw [nat_land_one, hdOdd]; rfl
  have hm0 : Nat.beq mBits 0 = false := Bool.eq_false_iff.mpr fun h => by have := Nat.eq_of_beq_eq_true h; omega
  simp only [hdLt3, hdLand, hm0, Bool.or_self, Bool.false_eq_true, ite_false]
  set d2 := Nat.mul d d; set s1 := Nat.add segStart 1
  set minVal := if Nat.ble d2 s1 then s1 else d2
  have hminVal : minVal = max (d * d) (segStart + 1) := by
    dsimp only [minVal, d2, s1]; simp only [nat_mul_eq, nat_add_eq]
    by_cases h : d * d ≤ segStart + 1
    · simp only [Nat.ble_eq.mpr h, ite_true, max_eq_right h]
    · have hf : Nat.ble (d * d) (segStart + 1) = false := Bool.eq_false_iff.mpr fun hc => h (Nat.le_of_ble_eq_true hc)
      simp only [hf, Bool.false_eq_true, ite_false, max_eq_left (Nat.le_of_not_ge h)]
  set q0 := Nat.div (Nat.add minVal (Nat.sub d 1)) d
  have hq0_ge : minVal ≤ q0 * d := by
    dsimp only [q0]; rw [nat_div_eq, nat_add_eq, nat_sub_eq]
    have hdm := Nat.div_add_mod (minVal + (d - 1)) d
    have hmlt := Nat.mod_lt (minVal + (d - 1)) (by omega : 0 < d)
    have hd1 : d - 1 + 1 = d := by omega
    nlinarith
  have hq0_min : ∀ k : ℕ, minVal ≤ k * d → q0 ≤ k := by
    intro k hk; dsimp only [q0]; rw [nat_div_eq, nat_add_eq, nat_sub_eq]
    have hd1 : d - 1 + 1 = d := by omega
    have hlt : minVal + (d - 1) < (k + 1) * d := by nlinarith
    have := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] : minVal + (d - 1) < d * (k + 1)); omega
  set q := if Nat.beq (Nat.land q0 1) 0 then Nat.add q0 1 else q0
  have hqOdd : q % 2 = 1 := by
    dsimp only [q]; rw [nat_land_one]
    by_cases h : q0 % 2 = 0
    · simp only [Nat.beq_eq.mpr h, ite_true, nat_add_eq]; omega
    · have hf : Nat.beq (q0 % 2) 0 = false := Bool.eq_false_iff.mpr fun hc => h (Nat.eq_of_beq_eq_true hc)
      simp only [hf, Bool.false_eq_true, ite_false]; omega
  have hq_ge : q0 ≤ q := by dsimp only [q]; split_ifs <;> [rw [nat_add_eq]; skip] <;> omega
  have hq_min_odd : ∀ k : ℕ, k % 2 = 1 → minVal ≤ k * d → q ≤ k := by
    intro k hkOdd hk; have hq0k := hq0_min k hk; dsimp only [q]; rw [nat_land_one]
    by_cases h : q0 % 2 = 0
    · simp only [Nat.beq_eq.mpr h, ite_true, nat_add_eq]; omega
    · have hf : Nat.beq (q0 % 2) 0 = false := Bool.eq_false_iff.mpr fun hc => h (Nat.eq_of_beq_eq_true hc)
      simp only [hf, Bool.false_eq_true, ite_false]; exact hq0k
  set firstOdd := Nat.mul q d
  have hfirstGe : minVal ≤ firstOdd := by dsimp only [firstOdd]; rw [nat_mul_eq]; exact hq0_ge.trans (Nat.mul_le_mul_right d hq_ge)
  have hfirstOdd : firstOdd % 2 = 1 := by dsimp only [firstOdd]; rw [nat_mul_eq, Nat.mul_mod, hqOdd, hdOdd]
  have hs1Le : segStart + 1 ≤ firstOdd := (le_max_right _ _).trans (hminVal ▸ hfirstGe)
  have hd2Le : d * d ≤ firstOdd := (le_max_left _ _).trans (hminVal ▸ hfirstGe)
  set j0 := Nat.shiftRight (Nat.sub firstOdd s1) 1
  have hj0_eq : firstOdd = segStart + 2 * j0 + 1 := by
    dsimp only [j0, s1]; rw [nat_shiftRight_div, nat_sub_eq, nat_add_eq]; omega
  set n := segStart + 2 * j + 1
  have hnOdd : n % 2 = 1 := by dsimp only [n]; omega
  by_cases hmJ0 : mBits ≤ j0
  · simp only [Nat.ble_eq.mpr hmJ0, ite_true, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨hd2n, k, hk⟩
    have hkOdd : k % 2 = 1 := by have : (d * k) % 2 = 1 := hk ▸ hnOdd; rw [Nat.mul_mod, hdOdd] at this; omega
    have hqk := hq_min_odd k hkOdd (by rw [hminVal, Nat.mul_comm k d, ← hk]; exact max_le hd2n (by dsimp only [n]; omega))
    have hfn : firstOdd ≤ n := by dsimp only [firstOdd]; rw [nat_mul_eq, hk, Nat.mul_comm]; exact Nat.mul_le_mul_left d hqk
    omega
  · have hbleF : Nat.ble mBits j0 = false := Bool.eq_false_iff.mpr fun hc => hmJ0 (Nat.le_of_ble_eq_true hc)
    simp only [hbleF, Bool.false_eq_true, ite_false]
    set cnt := Nat.add (Nat.div (Nat.sub (Nat.sub mBits 1) j0) d) 1
    set geo := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul cnt d)) 1) (Nat.sub (Nat.shiftLeft 1 d) 1)
    have hgeoEq : geo = (2 ^ (cnt * d) - 1) / (2 ^ d - 1) := by
      dsimp only [geo]; rw [nat_div_eq, nat_sub_eq, nat_sub_eq, nat_shiftLeft_mul, nat_shiftLeft_mul, nat_mul_eq, one_mul, one_mul]
    rw [nat_shiftLeft_eq, Nat.testBit_shiftLeft, hgeoEq, (geoMask_spec (by omega : 0 < d) cnt).2]
    simp only [ge_iff_le, decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · rintro ⟨hj0j, _, hmod0⟩
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hmod0
      have hnEq : n = firstOdd + 2 * (j - j0) := by dsimp only [n]; omega
      refine ⟨hd2Le.trans (by omega), ?_⟩
      rw [hnEq, ht]; exact dvd_add (by dsimp only [firstOdd]; rw [nat_mul_eq]; exact ⟨q, by ring⟩) ⟨2 * t, by ring⟩
    · rintro ⟨hd2n, k, hk⟩
      have hkOdd : k % 2 = 1 := by have : (d * k) % 2 = 1 := hk ▸ hnOdd; rw [Nat.mul_mod, hdOdd] at this; omega
      have hqk := hq_min_odd k hkOdd (by rw [hminVal, Nat.mul_comm k d, ← hk]; exact max_le hd2n (by dsimp only [n]; omega))
      have hfn : firstOdd ≤ n := by dsimp only [firstOdd]; rw [nat_mul_eq, hk, Nat.mul_comm]; exact Nat.mul_le_mul_left d hqk
      have hj0j : j0 ≤ j := by dsimp only [n] at hfn; omega
      have hltCnt : j - j0 < cnt * d := by
        dsimp only [cnt]; rw [nat_add_eq, nat_div_eq, nat_sub_eq, nat_sub_eq]
        have hdm := Nat.div_add_mod (mBits - 1 - j0) d
        have hmlt := Nat.mod_lt (mBits - 1 - j0) (by omega : 0 < d)
        have hle : j - j0 ≤ mBits - 1 - j0 := by omega
        nlinarith
      have hmod0 : (j - j0) % d = 0 := by
        have h2diff : 2 * (j - j0) = d * (k - q) := by
          have h1 : firstOdd = d * q := by dsimp only [firstOdd]; rw [nat_mul_eq, Nat.mul_comm]
          have h3 : n - firstOdd = 2 * (j - j0) := by dsimp only [n]; omega
          rw [← h3, hk, h1, Nat.mul_sub]
        have hcop : Nat.Coprime d 2 := by rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr hdOdd
        exact Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left ⟨k - q, h2diff⟩)
      exact ⟨hj0j, hltCnt, hmod0⟩

theorem buildSegCompMask_testBit {segStart mBits j : ℕ}
    (hEven : segStart % 2 = 0) (hj : j < mBits) :
    ∀ (ds : List ℕ) (acc : ℕ),
      (∀ d ∈ ds, 3 ≤ d ∧ d % 2 = 1) →
      ((buildSegCompMask segStart mBits ds acc).testBit j = true ↔
        acc.testBit j = true ∨ ∃ d ∈ ds, d * d ≤ segStart + 2 * j + 1 ∧ d ∣ (segStart + 2 * j + 1))
  | [], acc, _ => by simp [buildSegCompMask]
  | d :: ds, acc, hds => by
    unfold buildSegCompMask
    have hd := hds d (.head _)
    rw [buildSegCompMask_testBit hEven hj ds _ (fun x hx => hds x (.tail _ hx)),
      nat_lor_eq_or, Nat.testBit_or, Bool.or_eq_true, oddMultMaskSeg_testBit hEven hd.1 hd.2 hj]
    simp only [List.mem_cons]
    constructor
    · rintro ((hacc | hd0) | ⟨x, hx, h1, h2⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨d, Or.inl rfl, hd0.1, hd0.2⟩
      · exact Or.inr ⟨x, Or.inr hx, h1, h2⟩
    · rintro (hacc | ⟨x, rfl | hx, h1, h2⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨x, hx, h1, h2⟩

theorem buildAllOddMaskAux_testBit {mBits j : ℕ} (hj : j < mBits) :
    ∀ (rem d acc : ℕ), 3 ≤ d → d % 2 = 1 →
      ((buildAllOddMaskAux mBits rem d acc).testBit j = true ↔
        acc.testBit j = true ∨
        ∃ k < rem, (d + 2 * k) * (d + 2 * k) ≤ 2 * j + 1 ∧ (d + 2 * k) ∣ (2 * j + 1))
  | 0, _, acc, _, _ => by simp [buildAllOddMaskAux]
  | rem + 1, d, acc, hd3, hdOdd => by
    unfold buildAllOddMaskAux
    rw [nat_add_eq, buildAllOddMaskAux_testBit hj rem (d + 2) _ (by omega) (by omega),
      nat_lor_eq_or, Nat.testBit_or, Bool.or_eq_true,
      oddMultMaskSeg_testBit (by omega) hd3 hdOdd hj, Nat.zero_add]
    constructor
    · rintro ((hacc | hd0) | ⟨k, hk, h1, h2⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨0, Nat.succ_pos _, by simpa using hd0.1, by simpa using hd0.2⟩
      · exact Or.inr ⟨k + 1, Nat.succ_lt_succ hk,
          by simpa [show d + 2 * (k + 1) = d + 2 + 2 * k by omega] using h1,
          by simpa [show d + 2 * (k + 1) = d + 2 + 2 * k by omega] using h2⟩
    · rintro (hacc | ⟨k, hk, h1, h2⟩)
      · exact Or.inl (Or.inl hacc)
      · cases k with
        | zero => exact Or.inl (Or.inr ⟨by simpa using h1, by simpa using h2⟩)
        | succ k' =>
          exact Or.inr ⟨k', Nat.lt_of_succ_lt_succ hk,
            by simpa [show d + 2 + 2 * k' = d + 2 * (k' + 1) by omega] using h1,
            by simpa [show d + 2 + 2 * k' = d + 2 * (k' + 1) by omega] using h2⟩

theorem odd_prime_iff_no_odd_dvd {n : ℕ} (hn3 : 3 ≤ n) (hnOdd : n % 2 = 1) :
    n.Prime ↔ ∀ d : ℕ, 3 ≤ d → d % 2 = 1 → d * d ≤ n → ¬ (d ∣ n) := by
  constructor
  · intro hp d hd3 _ hd2 hdvd
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> nlinarith
  · intro hno
    refine Nat.prime_def_lt'.mpr ⟨by omega, fun m hm2 hmn hm => ?_⟩
    set p := n.minFac
    have hpP : p.Prime := Nat.minFac_prime (by omega)
    have hpDvd : p ∣ n := Nat.minFac_dvd n
    have hpSq : p * p ≤ n := by
      have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
      have hq2 : 2 ≤ n / m := by
        have : 1 < n / m := by nlinarith
        omega
      exact (Nat.mul_le_mul (Nat.minFac_le_of_dvd hm2 hm) (Nat.minFac_le_of_dvd hq2 (Nat.div_dvd_of_dvd hm))).trans_eq hmul
    have hpOdd : p % 2 = 1 := by
      by_contra h
      have h2n : 2 ∣ n := (Nat.dvd_of_mod_eq_zero (by omega)).trans hpDvd
      have := Nat.mod_eq_zero_of_dvd h2n; omega
    exact hno p (by have := hpP.two_le; omega) hpOdd hpSq hpDvd

/-- Exact primality characterization of `smallCompMask16384` for odd `3 ≤ n ≤ 16383`. -/
theorem smallCompMask16384_prime {n : ℕ} (hn3 : 3 ≤ n) (hnLe : n ≤ 16383) (hnOdd : n % 2 = 1) :
    smallCompMask16384.testBit (n / 2) = false ↔ n.Prime := by
  have hj : n / 2 < 8192 := by omega
  have h2j : 2 * (n / 2) + 1 = n := by omega
  have htb := buildAllOddMaskAux_testBit hj 63 3 0 (by omega) (by omega)
  rw [h2j, Nat.zero_testBit] at htb
  rw [show smallCompMask16384 = buildAllOddMaskAux 8192 63 3 0 from rfl,
    Bool.eq_false_iff, ne_eq, htb, odd_prime_iff_no_odd_dvd hn3 hnOdd]
  simp only [Bool.false_eq_true, false_or, not_exists, not_and]
  constructor
  · intro h d hd3 hdOdd hd2 hdvd
    have hd127 : d ≤ 127 := by nlinarith
    have hk : (d - 3) / 2 < 63 := by omega
    have hdeq : 3 + 2 * ((d - 3) / 2) = d := by omega
    exact h ((d - 3) / 2) hk (hdeq.symm ▸ hd2) (hdeq.symm ▸ hdvd)
  · intro h k hk h1 h2
    exact h (3 + 2 * k) (by omega) (by omega) h1 h2

/-! ### 3. Q40 Sound Interval Log Step (`logStep40_sound`, `nextLog40_sound`) -/

private theorem log_one_add_bounds {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 ≤ Real.log (1 + u) ∧
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  constructor
  · let f : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (t ^ 4 / (1 + t)) t := by
      intro t ht
      have ht1 : (1 + t : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log ht1
      have h2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3 - s ^ 4 / 4)
          (1 - t + t ^ 2 - t ^ 3) t := by
        exact (((hasDerivAt_id t).sub (by simpa using (hasDerivAt_pow 2 t).div_const 2)).add
          (by simpa using (hasDerivAt_pow 3 t).div_const 3)).sub
          (by simpa using (hasDerivAt_pow 4 t).div_const 4)
      convert h1.sub h2 using 1; field_simp [ht1]; ring
    have h0 : f 0 ≤ f u := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hderiv t (interior_subset ht)).deriv]; have := Set.mem_Ici.mp (interior_subset ht); positivity)
      (Set.mem_Ici.mpr le_rfl) hu hu
    simp only [f, add_zero, Real.log_one, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div, sub_zero] at h0
    linarith
  · let g : ℝ → ℝ := fun t => (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t ^ 3 / (1 + t)) t := by
      intro t ht
      have ht1 : (1 + t : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log ht1
      have h2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3) (1 - t + t ^ 2) t :=
        ((hasDerivAt_id t).sub (by simpa using (hasDerivAt_pow 2 t).div_const 2)).add
          (by simpa using (hasDerivAt_pow 3 t).div_const 3)
      convert h2.sub h1 using 1; field_simp [ht1]; ring
    have h0 : g 0 ≤ g u := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hderiv t (interior_subset ht)).deriv]; have := Set.mem_Ici.mp (interior_subset ht); positivity)
      (Set.mem_Ici.mpr le_rfl) hu hu
    simp only [g, add_zero, Real.log_one, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div, sub_zero] at h0
    linarith

private theorem nat_sub_div_le_of_sub_le {a b : ℕ} {y : ℝ} (hy : 0 ≤ y)
    (h : (a : ℝ) / Q40R - (b : ℝ) / Q40R ≤ y) :
    ((Nat.sub a b : ℕ) : ℝ) / Q40R ≤ y := by
  rw [nat_sub_eq]
  by_cases hba : b ≤ a
  · rw [Nat.cast_sub hba, sub_div]; exact h
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hba), Nat.cast_zero, zero_div]; exact hy

private theorem sub_le_nat_sub_div {a b : ℕ} {y : ℝ}
    (h : y ≤ (a : ℝ) / Q40R - (b : ℝ) / Q40R) :
    y ≤ ((Nat.sub a b : ℕ) : ℝ) / Q40R := by
  rw [nat_sub_eq]
  by_cases hba : b ≤ a
  · rw [Nat.cast_sub hba, sub_div]; exact h
  · have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast (show a < b by omega)
    have hneg : (a : ℝ) / Q40R - (b : ℝ) / Q40R < 0 := by
      rw [← sub_div]; exact div_neg_of_neg_of_pos (by linarith) Q40R_pos
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hba), Nat.cast_zero, zero_div]; linarith

private theorem nat_div_le_real_div (a d : ℕ) (hd : 0 < d) :
    ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]; exact_mod_cast Nat.div_mul_le_self a d

private theorem real_div_le_nat_div_add (a d : ℕ) (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (((a + (d - 1)) / d : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
  have h1 : a ≤ ((a + (d - 1)) / d) * d := by
    have hdm := Nat.div_add_mod (a + (d - 1)) d
    have hmlt := Nat.mod_lt (a + (d - 1)) hd
    have hd1 : d - 1 + 1 = d := by omega
    nlinarith
  exact_mod_cast h1

private theorem q40_mul_shiftRight_le {a b : ℕ} {x y : ℝ}
    (ha : (a : ℝ) / Q40R ≤ x) (hb : (b : ℝ) / Q40R ≤ y) (hx : 0 ≤ x) :
    ((Nat.shiftRight (Nat.mul a b) 40 : ℕ) : ℝ) / Q40R ≤ x * y := by
  have h1 : ((Nat.shiftRight (Nat.mul a b) 40 : ℕ) : ℝ) ≤ ((a * b : ℕ) : ℝ) / Q40R := by
    rw [nat_shiftRight_div, nat_mul_eq, ← show ((2 ^ 40 : ℕ) : ℝ) = Q40R by unfold Q40R Q40N; norm_num]
    exact nat_div_le_real_div (a * b) (2 ^ 40) (by positivity)
  have h2 : ((Nat.shiftRight (Nat.mul a b) 40 : ℕ) : ℝ) / Q40R ≤ ((a : ℝ) / Q40R) * ((b : ℝ) / Q40R) := by
    refine (div_le_div_of_nonneg_right h1 Q40R_pos.le).trans_eq ?_; rw [Nat.cast_mul]; ring
  exact h2.trans (mul_le_mul ha hb (div_nonneg (Nat.cast_nonneg _) Q40R_pos.le) hx)

private theorem q40_mul_shiftRight_add_one_ge {a b : ℕ} {x y : ℝ}
    (ha : x ≤ (a : ℝ) / Q40R) (hb : y ≤ (b : ℝ) / Q40R) (_hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ≤ ((Nat.add (Nat.shiftRight (Nat.mul a b) 40) 1 : ℕ) : ℝ) / Q40R := by
  have h1 : ((a * b : ℕ) : ℝ) / Q40R ≤ ((Nat.add (Nat.shiftRight (Nat.mul a b) 40) 1 : ℕ) : ℝ) := by
    rw [nat_add_eq, nat_shiftRight_div, nat_mul_eq, Q40R_eq]
    have hlt : a * b < (a * b / 2 ^ 40 + 1) * 2 ^ 40 := by
      have hdm := Nat.div_add_mod (a * b) (2 ^ 40)
      have hmlt := Nat.mod_lt (a * b) (by positivity : 0 < 2 ^ 40); nlinarith
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast hlt.le
  have h2 : ((a : ℝ) / Q40R) * ((b : ℝ) / Q40R) ≤ ((Nat.add (Nat.shiftRight (Nat.mul a b) 40) 1 : ℕ) : ℝ) / Q40R := by
    refine le_trans ?_ (div_le_div_of_nonneg_right h1 Q40R_pos.le); rw [Nat.cast_mul]; ring_nf; exact le_rfl
  exact (mul_le_mul ha hb hy (div_nonneg (Nat.cast_nonneg _) Q40R_pos.le)).trans h2

theorem logStep40_sound {lgLo lgHi B W : ℕ} (hB : 0 < B)
    (hLo : (lgLo : ℝ) / Q40R ≤ Real.log (B : ℝ))
    (hHi : Real.log (B : ℝ) ≤ (lgHi : ℝ) / Q40R) :
    ((logStep40 lgLo lgHi B W).lo : ℝ) / Q40R ≤ Real.log ((B + W : ℕ) : ℝ) ∧
    Real.log ((B + W : ℕ) : ℝ) ≤ ((logStep40 lgLo lgHi B W).hi : ℝ) / Q40R := by
  unfold logStep40; dsimp only
  have hBR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  set u : ℝ := (W : ℝ) / (B : ℝ)
  have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hBR.le
  have hlogEq : Real.log ((B + W : ℕ) : ℝ) = Real.log (B : ℝ) + Real.log (1 + u) := by
    rw [show ((B + W : ℕ) : ℝ) = (B : ℝ) * (1 + u) by dsimp only [u]; push_cast; field_simp [hBR.ne'],
      Real.log_mul hBR.ne' (by linarith)]
  have hlogNN : 0 ≤ Real.log ((B + W : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B + W by omega))
  set uLo := Nat.div (Nat.shiftLeft W 40) B; set uHi := Nat.add uLo 1
  have hq : ((2 ^ 40 : ℕ) : ℝ) = Q40R := by unfold Q40R Q40N; norm_num
  have huLo : (uLo : ℝ) / Q40R ≤ u := by
    have h1 : (uLo : ℝ) ≤ ((W * 2 ^ 40 : ℕ) : ℝ) / (B : ℝ) := by
      dsimp only [uLo]; rw [nat_div_eq, nat_shiftLeft_mul]; exact nat_div_le_real_div (W * 2 ^ 40) B hB
    refine (div_le_div_of_nonneg_right h1 Q40R_pos.le).trans_eq ?_
    dsimp only [u]; rw [Nat.cast_mul, hq]; field_simp [hBR.ne', Q40R_pos.ne']
  have huHi : u ≤ (uHi : ℝ) / Q40R := by
    have h1 : ((W * 2 ^ 40 : ℕ) : ℝ) / (B : ℝ) ≤ (uHi : ℝ) := by
      dsimp only [uHi, uLo]; rw [nat_add_eq, nat_div_eq, nat_shiftLeft_mul]
      have hdm := Nat.div_add_mod (W * 2 ^ 40) B; have hmlt := Nat.mod_lt (W * 2 ^ 40) hB
      rw [div_le_iff₀ hBR]; exact_mod_cast (show W * 2 ^ 40 ≤ (W * 2 ^ 40 / B + 1) * B by nlinarith)
    refine le_trans ?_ (div_le_div_of_nonneg_right h1 Q40R_pos.le)
    dsimp only [u]; rw [Nat.cast_mul, hq]; field_simp [hBR.ne', Q40R_pos.ne']; exact le_rfl
  set u2Lo := Nat.shiftRight (Nat.mul uLo uLo) 40
  set u2Hi := Nat.add (Nat.shiftRight (Nat.mul uHi uHi) 40) 1
  have hu2Lo : (u2Lo : ℝ) / Q40R ≤ u ^ 2 := by rw [sq]; exact q40_mul_shiftRight_le huLo huLo hu0
  have hu2Hi : u ^ 2 ≤ (u2Hi : ℝ) / Q40R := by rw [sq]; exact q40_mul_shiftRight_add_one_ge huHi huHi hu0 hu0
  set u3Lo := Nat.shiftRight (Nat.mul u2Lo uLo) 40
  set u3Hi := Nat.add (Nat.shiftRight (Nat.mul u2Hi uHi) 40) 1
  have hu3Lo : (u3Lo : ℝ) / Q40R ≤ u ^ 3 := by rw [show u ^ 3 = u ^ 2 * u by ring]; exact q40_mul_shiftRight_le hu2Lo huLo (sq_nonneg u)
  have hu3Hi : u ^ 3 ≤ (u3Hi : ℝ) / Q40R := by rw [show u ^ 3 = u ^ 2 * u by ring]; exact q40_mul_shiftRight_add_one_ge hu2Hi huHi (sq_nonneg u) hu0
  set u4Hi := Nat.add (Nat.shiftRight (Nat.mul u2Hi u2Hi) 40) 1
  have hu4Hi : u ^ 4 ≤ (u4Hi : ℝ) / Q40R := by rw [show u ^ 4 = u ^ 2 * u ^ 2 by ring]; exact q40_mul_shiftRight_add_one_ge hu2Hi hu2Hi (sq_nonneg u) (sq_nonneg u)
  have h3Lo : ((Nat.div u3Lo 3 : ℕ) : ℝ) / Q40R ≤ u ^ 3 / 3 := by
    rw [nat_div_eq]; have h1 := div_le_div_of_nonneg_right (nat_div_le_real_div u3Lo 3 (by omega)) Q40R_pos.le
    calc ((u3Lo / 3 : ℕ) : ℝ) / Q40R ≤ ((u3Lo : ℝ) / 3) / Q40R := by simpa using h1
      _ = ((u3Lo : ℝ) / Q40R) / 3 := by ring
      _ ≤ u ^ 3 / 3 := by linarith
  have h3Hi : u ^ 3 / 3 ≤ ((Nat.div (Nat.add u3Hi 2) 3 : ℕ) : ℝ) / Q40R := by
    rw [nat_div_eq, nat_add_eq]; have h1 := div_le_div_of_nonneg_right (real_div_le_nat_div_add u3Hi 3 (by omega)) Q40R_pos.le
    calc u ^ 3 / 3 ≤ ((u3Hi : ℝ) / Q40R) / 3 := by linarith
      _ = ((u3Hi : ℝ) / 3) / Q40R := by ring
      _ ≤ (((u3Hi + 2) / 3 : ℕ) : ℝ) / Q40R := by simpa using h1
  have h2Lo : ((Nat.shiftRight u2Lo 1 : ℕ) : ℝ) / Q40R ≤ u ^ 2 / 2 := by
    rw [nat_shiftRight_div]; have h1 := div_le_div_of_nonneg_right (nat_div_le_real_div u2Lo 2 (by omega)) Q40R_pos.le
    calc ((u2Lo / 2 : ℕ) : ℝ) / Q40R ≤ ((u2Lo : ℝ) / 2) / Q40R := by simpa using h1
      _ = ((u2Lo : ℝ) / Q40R) / 2 := by ring
      _ ≤ u ^ 2 / 2 := by linarith
  have h2Hi : u ^ 2 / 2 ≤ ((Nat.shiftRight (Nat.add u2Hi 1) 1 : ℕ) : ℝ) / Q40R := by
    rw [nat_shiftRight_div, nat_add_eq]; have h1 := div_le_div_of_nonneg_right (real_div_le_nat_div_add u2Hi 2 (by omega)) Q40R_pos.le
    calc u ^ 2 / 2 ≤ ((u2Hi : ℝ) / Q40R) / 2 := by linarith
      _ = ((u2Hi : ℝ) / 2) / Q40R := by ring
      _ ≤ (((u2Hi + 1) / 2 : ℕ) : ℝ) / Q40R := by simpa using h1
  have h4Hi : u ^ 4 / 4 ≤ ((Nat.shiftRight (Nat.add u4Hi 3) 2 : ℕ) : ℝ) / Q40R := by
    rw [nat_shiftRight_div, nat_add_eq]; have h1 := div_le_div_of_nonneg_right (real_div_le_nat_div_add u4Hi 4 (by omega)) Q40R_pos.le
    calc u ^ 4 / 4 ≤ ((u4Hi : ℝ) / Q40R) / 4 := by linarith
      _ = ((u4Hi : ℝ) / 4) / Q40R := by ring
      _ ≤ (((u4Hi + 3) / 4 : ℕ) : ℝ) / Q40R := by simpa using h1
  obtain ⟨hLogLo, hLogHi⟩ := log_one_add_bounds hu0
  constructor
  · refine nat_sub_div_le_of_sub_le hlogNN ?_; rw [hlogEq]; simp only [nat_add_eq, Nat.cast_add, add_div]; linarith
  · refine sub_le_nat_sub_div ?_; rw [hlogEq]; simp only [nat_add_eq, Nat.cast_add, add_div]; linarith

private theorem midSmallLog96_step {p lgP n : ℕ} (hp : 2 ≤ p) (hn : p ≤ n)
    (hdiv : n % p = 0) (hlgP : |(lgP : ℝ) / Q96R - Real.log p| ≤ 1 / Q96R)
    {acc k : ℕ} (hacc : |(acc : ℝ) / Q96R - Real.log (n / p : ℕ)| ≤ (k : ℝ) / Q96R) :
    |((Nat.add lgP acc : ℕ) : ℝ) / Q96R - Real.log n| ≤ ((k + 1 : ℕ) : ℝ) / Q96R := by
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
  have hqPos : 0 < n / p := Nat.div_pos hn (by omega)
  have hlog : Real.log (n : ℝ) = Real.log (p : ℝ) + Real.log ((n / p : ℕ) : ℝ) := by
    rw [show (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) by exact_mod_cast hmul.symm,
      Real.log_mul (by exact_mod_cast (show 0 < p by omega) |>.ne') (by exact_mod_cast hqPos.ne')]
  rw [nat_add_eq, Nat.cast_add, add_div, hlog,
    show (lgP : ℝ) / Q96R + (acc : ℝ) / Q96R - (Real.log p + Real.log (n / p : ℕ)) =
      ((lgP : ℝ) / Q96R - Real.log p) + ((acc : ℝ) / Q96R - Real.log (n / p : ℕ)) by ring,
    Nat.cast_add, Nat.cast_one, add_div]
  exact (abs_add_le _ _).trans (by linarith only [hlgP, hacc])

private theorem midSmallLog96_spec : ∀ (fuel n : ℕ), 1 ≤ n → n ≤ 32 → n ≤ 2 ^ fuel →
    |((Stage3MidRangeKernel.smallLog96 fuel n : ℕ) : ℝ) / Q96R - Real.log n| ≤ (fuel : ℝ) / Q96R
  | 0, n, hn1, _, hpow => by
    have hn : n = 1 := by simp at hpow; omega
    subst hn; simp [Stage3MidRangeKernel.smallLog96]
  | fuel + 1, n, hn1, hn32, hpow => by
    unfold Stage3MidRangeKernel.smallLog96
    by_cases h1 : n ≤ 1
    · have hn : n = 1 := by omega
      subst hn; simp [Nat.ble, Q96R]; positivity
    · have hble : Nat.ble n 1 = false := Bool.eq_false_iff.mpr fun hc => h1 (Nat.le_of_ble_eq_true hc)
      simp only [hble, Bool.false_eq_true, ite_false]
      have hrec : ∀ p : ℕ, 2 ≤ p → n % p = 0 → 1 ≤ n / p ∧ n / p ≤ 32 ∧ n / p ≤ 2 ^ fuel := by
        intro p hp hd
        have hpn : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hd)
        refine ⟨Nat.div_pos hpn (by omega), (Nat.div_le_self n p).trans hn32, ?_⟩
        have h2 : 2 * (n / p) ≤ n := (Nat.mul_le_mul_right _ hp).trans_eq (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd))
        have hpow' : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      have hvc := verifiedQ96Consts
      by_cases h2 : Nat.beq (Nat.land n 1) 0 = true
      · simp only [h2, ite_true]
        have hm2 : n % 2 = 0 := by have := Nat.eq_of_beq_eq_true h2; rwa [nat_land_one] at this
        rw [show Nat.shiftRight n 1 = n / 2 by rw [nat_shiftRight_div]; rfl]
        have ⟨a, b, c⟩ := hrec 2 (by omega) hm2
        exact midSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm2)) hm2 hvc.log2 (midSmallLog96_spec fuel (n / 2) a b c)
      · simp only [h2, Bool.false_eq_true, ite_false]
        by_cases h3 : Nat.beq (Nat.mod n 3) 0 = true
        · simp only [h3, ite_true]; have hm := Nat.eq_of_beq_eq_true h3; have ⟨a, b, c⟩ := hrec 3 (by omega) hm
          exact midSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log3 (midSmallLog96_spec fuel (n / 3) a b c)
        · simp only [h3, Bool.false_eq_true, ite_false]
          by_cases h5 : Nat.beq (Nat.mod n 5) 0 = true
          · simp only [h5, ite_true]; have hm := Nat.eq_of_beq_eq_true h5; have ⟨a, b, c⟩ := hrec 5 (by omega) hm
            exact midSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log5 (midSmallLog96_spec fuel (n / 5) a b c)
          · simp only [h5, Bool.false_eq_true, ite_false]
            by_cases h7 : Nat.beq (Nat.mod n 7) 0 = true
            · simp only [h7, ite_true]; have hm := Nat.eq_of_beq_eq_true h7; have ⟨a, b, c⟩ := hrec 7 (by omega) hm
              exact midSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log7 (midSmallLog96_spec fuel (n / 7) a b c)
            · simp only [h7, Bool.false_eq_true, ite_false]
              by_cases h11 : Nat.beq (Nat.mod n 11) 0 = true
              · simp only [h11, ite_true]; have hm := Nat.eq_of_beq_eq_true h11; have ⟨a, b, c⟩ := hrec 11 (by omega) hm
                exact midSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log11 (midSmallLog96_spec fuel (n / 11) a b c)
              · simp only [h11, Bool.false_eq_true, ite_false]
                by_cases h13 : Nat.beq (Nat.mod n 13) 0 = true
                · simp only [h13, ite_true]; have hm := Nat.eq_of_beq_eq_true h13; have ⟨a, b, c⟩ := hrec 13 (by omega) hm
                  exact midSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log13 (midSmallLog96_spec fuel (n / 13) a b c)
                · simp only [h13, Bool.false_eq_true, ite_false]
                  by_cases h17 : Nat.beq (Nat.mod n 17) 0 = true
                  · simp only [h17, ite_true]; have hm := Nat.eq_of_beq_eq_true h17; have ⟨a, b, c⟩ := hrec 17 (by omega) hm
                    exact midSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log17 (midSmallLog96_spec fuel (n / 17) a b c)
                  · simp only [h17, Bool.false_eq_true, ite_false]
                    by_cases h19 : Nat.beq (Nat.mod n 19) 0 = true
                    · simp only [h19, ite_true]; have hm := Nat.eq_of_beq_eq_true h19; have ⟨a, b, c⟩ := hrec 19 (by omega) hm
                      exact midSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log19 (midSmallLog96_spec fuel (n / 19) a b c)
                    · simp only [h19, Bool.false_eq_true, ite_false]
                      by_cases h23 : Nat.beq (Nat.mod n 23) 0 = true
                      · simp only [h23, ite_true]; have hm := Nat.eq_of_beq_eq_true h23; have ⟨a, b, c⟩ := hrec 23 (by omega) hm
                        exact midSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log23 (midSmallLog96_spec fuel (n / 23) a b c)
                      · simp only [h23, Bool.false_eq_true, ite_false]
                        by_cases h29 : Nat.beq (Nat.mod n 29) 0 = true
                        · simp only [h29, ite_true]; have hm := Nat.eq_of_beq_eq_true h29; have ⟨a, b, c⟩ := hrec 29 (by omega) hm
                          exact midSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log29 (midSmallLog96_spec fuel (n / 29) a b c)
                        · simp only [h29, Bool.false_eq_true, ite_false]
                          by_cases h31 : Nat.beq (Nat.mod n 31) 0 = true
                          · simp only [h31, ite_true]; have hm := Nat.eq_of_beq_eq_true h31; have ⟨a, b, c⟩ := hrec 31 (by omega) hm
                            exact midSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)) hm hvc.log31 (midSmallLog96_spec fuel (n / 31) a b c)
                          · exfalso
                            have hall : ∀ k : ℕ, 2 ≤ k → k ≤ 32 →
                                k % 2 = 0 ∨ k % 3 = 0 ∨ k % 5 = 0 ∨ k % 7 = 0 ∨ k % 11 = 0 ∨
                                k % 13 = 0 ∨ k % 17 = 0 ∨ k % 19 = 0 ∨ k % 23 = 0 ∨ k % 29 = 0 ∨ k % 31 = 0 := by decide
                            have hland : Nat.land n 1 = n % 2 := nat_land_one n
                            rcases hall n (by omega) hn32 with h | h | h | h | h | h | h | h | h | h | h
                            · exact h2 (Nat.beq_eq.mpr (by rw [hland]; exact h))
                            · exact h3 (Nat.beq_eq.mpr h)
                            · exact h5 (Nat.beq_eq.mpr h)
                            · exact h7 (Nat.beq_eq.mpr h)
                            · exact h11 (Nat.beq_eq.mpr h)
                            · exact h13 (Nat.beq_eq.mpr h)
                            · exact h17 (Nat.beq_eq.mpr h)
                            · exact h19 (Nat.beq_eq.mpr h)
                            · exact h23 (Nat.beq_eq.mpr h)
                            · exact h29 (Nat.beq_eq.mpr h)
                            · exact h31 (Nat.beq_eq.mpr h)

theorem nextLog40_sound {n prevLo prevHi : ℕ} (hn : 2 ≤ n)
    (hprev : 32 < n → (prevLo : ℝ) / Q40R ≤ Real.log ((n - 1 : ℕ) : ℝ) ∧
                       Real.log ((n - 1 : ℕ) : ℝ) ≤ (prevHi : ℝ) / Q40R) :
    ((nextLog40 n prevLo prevHi).lo : ℝ) / Q40R ≤ Real.log (n : ℝ) ∧
    Real.log (n : ℝ) ≤ ((nextLog40 n prevLo prevHi).hi : ℝ) / Q40R := by
  unfold nextLog40
  by_cases h32 : n ≤ 32
  · simp only [Nat.ble_eq.mpr h32, ite_true]
    set lg96 := Stage3MidRangeKernel.smallLog96 6 n
    have hsp := midSmallLog96_spec 6 n (by omega) h32 (by omega)
    have hq96 : Q96R = Q40R * (2 : ℝ) ^ 56 := by unfold Q96R Q40R Q40N; push_cast; norm_num
    have h256 : (0 : ℝ) < (2 : ℝ) ^ 56 := by positivity
    have hlogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    constructor
    · by_cases h6 : 6 ≤ lg96
      · have hdiv : ((Nat.shiftRight (Nat.sub lg96 6) 56 : ℕ) : ℝ) ≤ ((lg96 - 6 : ℕ) : ℝ) / (2 : ℝ) ^ 56 := by
          rw [nat_shiftRight_div, nat_sub_eq, ← show ((2 ^ 56 : ℕ) : ℝ) = (2 : ℝ) ^ 56 by norm_num]
          exact nat_div_le_real_div (lg96 - 6) (2 ^ 56) (by positivity)
        have h1 := div_le_div_of_nonneg_right hdiv Q40R_pos.le
        rw [show (((lg96 - 6 : ℕ) : ℝ) / (2 : ℝ) ^ 56) / Q40R = (lg96 : ℝ) / Q96R - 6 / Q96R by rw [Nat.cast_sub h6, hq96]; push_cast; ring] at h1
        linarith [(abs_le.mp hsp).2]
      · rw [nat_sub_eq, Nat.sub_eq_zero_of_le (by omega), nat_shiftRight_eq, Nat.zero_shiftRight, Nat.cast_zero, zero_div]; exact hlogNN
    · have hdiv : ((lg96 + 6 : ℕ) : ℝ) / (2 : ℝ) ^ 56 ≤ ((Nat.add (Nat.shiftRight (Nat.add lg96 6) 56) 1 : ℕ) : ℝ) := by
        rw [nat_add_eq, nat_shiftRight_div, nat_add_eq]
        have hdm := Nat.div_add_mod (lg96 + 6) (2 ^ 56); have hmlt := Nat.mod_lt (lg96 + 6) (by positivity : 0 < 2 ^ 56)
        rw [div_le_iff₀ h256]; exact_mod_cast (show lg96 + 6 ≤ ((lg96 + 6) / 2 ^ 56 + 1) * 2 ^ 56 by nlinarith)
      have h1 := div_le_div_of_nonneg_right hdiv Q40R_pos.le
      rw [show (((lg96 + 6 : ℕ) : ℝ) / (2 : ℝ) ^ 56) / Q40R = (lg96 : ℝ) / Q96R + 6 / Q96R by rw [Nat.cast_add, hq96]; push_cast; ring] at h1
      linarith [(abs_le.mp hsp).1]
  · have hble : Nat.ble n 32 = false := Bool.eq_false_iff.mpr fun hc => h32 (Nat.le_of_ble_eq_true hc)
    simp only [hble, Bool.false_eq_true, ite_false]
    have ⟨hLo, hHi⟩ := hprev (by omega)
    rw [nat_sub_eq]
    simpa only [show n - 1 + 1 = n by omega] using logStep40_sound (W := 1) (by omega : 0 < n - 1) hLo hHi

/-! ### 4. Monotone Block-Sandwich & Q40 Inequality Checks -/

private theorem sub_094_sqrt_mono' {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a - (47 / 50 : ℝ) * Real.sqrt a ≤ b - (47 / 50 : ℝ) * Real.sqrt b := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hsa : 1 ≤ Real.sqrt a := by simpa using Real.sqrt_le_sqrt ha
  have hsb : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hdiff : (b - (47 / 50 : ℝ) * Real.sqrt b) - (a - (47 / 50 : ℝ) * Real.sqrt a) =
      (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a - 47 / 50) := by
    have ha2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0
    have hb2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0
    nlinarith only [ha2, hb2]
  nlinarith only [hdiff, hsa, hsb]

theorem psiBoundOn_of_block_bounds {B B' : ℕ} (hB : 1 ≤ B) (_hord : B ≤ B')
    (hUp : Chebyshev.psi (B' : ℝ) ≤ (B : ℝ) + (47 / 50 : ℝ) * Real.sqrt (B : ℝ))
    (hDn : (B' : ℝ) - (47 / 50 : ℝ) * Real.sqrt (B' : ℝ) ≤ Chebyshev.psi (B : ℝ)) :
    Buthe.PsiBoundOn B B' := by
  intro x hxLo hxHi
  have hx1 : (1 : ℝ) ≤ x := by linarith [(by exact_mod_cast hB : (1 : ℝ) ≤ (B : ℝ))]
  have hpsiUp : Chebyshev.psi x ≤ Chebyshev.psi (B' : ℝ) := Chebyshev.psi_mono hxHi
  have hpsiDn : Chebyshev.psi (B : ℝ) ≤ Chebyshev.psi x := Chebyshev.psi_mono hxLo.le
  have hsqUp : Real.sqrt (B : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hxLo.le
  have hsubDn : x - (47 / 50 : ℝ) * Real.sqrt x ≤ (B' : ℝ) - (47 / 50 : ℝ) * Real.sqrt (B' : ℝ) :=
    sub_094_sqrt_mono' hx1 hxHi
  rw [abs_sub_le_iff]; constructor <;> linarith

theorem sq_check_up_sound {psiHi' B : ℕ}
    (hok : Nat.ble (Nat.mul 2500 (Nat.mul (Nat.sub psiHi' (Nat.shiftLeft B 40))
                                          (Nat.sub psiHi' (Nat.shiftLeft B 40))))
                   (Nat.mul 2209 (Nat.shiftLeft B 80)) = true) :
    (psiHi' : ℝ) / Q40R ≤ (B : ℝ) + (47 / 50 : ℝ) * Real.sqrt (B : ℝ) := by
  have hq : ((2 ^ 40 : ℕ) : ℝ) = Q40R := by unfold Q40R Q40N; norm_num
  by_cases hle : psiHi' ≤ Nat.shiftLeft B 40
  · rw [nat_shiftLeft_mul] at hle
    have hR : (psiHi' : ℝ) ≤ (B : ℝ) * Q40R := by
      have hcast : (psiHi' : ℝ) ≤ ((B * 2 ^ 40 : ℕ) : ℝ) := by exact_mod_cast hle
      rwa [Nat.cast_mul, hq] at hcast
    linarith [(div_le_iff₀ Q40R_pos).mpr hR, Real.sqrt_nonneg (B : ℝ)]
  · have hnat := Nat.le_of_ble_eq_true hok
    simp only [nat_mul_eq, nat_sub_eq, nat_shiftLeft_mul] at hnat
    set d := psiHi' - B * 2 ^ 40
    have hdR : (d : ℝ) / Q40R = (psiHi' : ℝ) / Q40R - (B : ℝ) := by
      have hge : B * 2 ^ 40 ≤ psiHi' := by rw [nat_shiftLeft_mul] at hle; omega
      dsimp only [d]; rw [Nat.cast_sub hge, sub_div, Nat.cast_mul, hq, mul_div_cancel_right₀ _ Q40R_pos.ne']
    have hsqR : (50 * ((d : ℝ) / Q40R)) ^ 2 ≤ (47 * Real.sqrt (B : ℝ)) ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right (show ((2500 * (d * d) : ℕ) : ℝ) ≤ ((2209 * (B * 2 ^ 80) : ℕ) : ℝ) by exact_mod_cast hnat) (sq_pos_of_pos Q40R_pos).le
      have h80 : ((2 ^ 80 : ℕ) : ℝ) = Q40R ^ 2 := by rw [Q40R_eq]; norm_num
      calc (50 * ((d : ℝ) / Q40R)) ^ 2 = ((2500 * (d * d) : ℕ) : ℝ) / Q40R ^ 2 := by push_cast; ring
        _ ≤ ((2209 * (B * 2 ^ 80) : ℕ) : ℝ) / Q40R ^ 2 := hdiv
        _ = 2209 * (B : ℝ) := by rw [Nat.cast_mul, Nat.cast_mul, h80]; field_simp [Q40R_pos.ne']; ring
        _ = (47 * Real.sqrt (B : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg B)]; norm_num
    have hlin : 50 * ((d : ℝ) / Q40R) ≤ 47 * Real.sqrt (B : ℝ) := by nlinarith only [hsqR, (by positivity : 0 ≤ 50 * ((d : ℝ) / Q40R)), (by positivity : 0 ≤ 47 * Real.sqrt (B : ℝ))]
    rw [hdR] at hlin; linarith

theorem sq_check_dn_sound {psiLo B' : ℕ}
    (hok : Nat.ble (Nat.mul 2500 (Nat.mul (Nat.sub (Nat.shiftLeft B' 40) psiLo)
                                          (Nat.sub (Nat.shiftLeft B' 40) psiLo)))
                   (Nat.mul 2209 (Nat.shiftLeft B' 80)) = true) :
    (B' : ℝ) - (47 / 50 : ℝ) * Real.sqrt (B' : ℝ) ≤ (psiLo : ℝ) / Q40R := by
  have hq : ((2 ^ 40 : ℕ) : ℝ) = Q40R := by unfold Q40R Q40N; norm_num
  by_cases hle : Nat.shiftLeft B' 40 ≤ psiLo
  · rw [nat_shiftLeft_mul] at hle
    have hR : (B' : ℝ) * Q40R ≤ (psiLo : ℝ) := by
      have hcast : ((B' * 2 ^ 40 : ℕ) : ℝ) ≤ (psiLo : ℝ) := by exact_mod_cast hle
      rwa [Nat.cast_mul, hq] at hcast
    linarith [(le_div_iff₀ Q40R_pos).mpr hR, Real.sqrt_nonneg (B' : ℝ)]
  · have hnat := Nat.le_of_ble_eq_true hok
    simp only [nat_mul_eq, nat_sub_eq, nat_shiftLeft_mul] at hnat
    set d := B' * 2 ^ 40 - psiLo
    have hdR : (d : ℝ) / Q40R = (B' : ℝ) - (psiLo : ℝ) / Q40R := by
      have hge : psiLo ≤ B' * 2 ^ 40 := by rw [nat_shiftLeft_mul] at hle; omega
      dsimp only [d]; rw [Nat.cast_sub hge, sub_div, Nat.cast_mul, hq, mul_div_cancel_right₀ _ Q40R_pos.ne']
    have hsqR : (50 * ((d : ℝ) / Q40R)) ^ 2 ≤ (47 * Real.sqrt (B' : ℝ)) ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right (show ((2500 * (d * d) : ℕ) : ℝ) ≤ ((2209 * (B' * 2 ^ 80) : ℕ) : ℝ) by exact_mod_cast hnat) (sq_pos_of_pos Q40R_pos).le
      have h80 : ((2 ^ 80 : ℕ) : ℝ) = Q40R ^ 2 := by rw [Q40R_eq]; norm_num
      calc (50 * ((d : ℝ) / Q40R)) ^ 2 = ((2500 * (d * d) : ℕ) : ℝ) / Q40R ^ 2 := by push_cast; ring
        _ ≤ ((2209 * (B' * 2 ^ 80) : ℕ) : ℝ) / Q40R ^ 2 := hdiv
        _ = 2209 * (B' : ℝ) := by rw [Nat.cast_mul, Nat.cast_mul, h80]; field_simp [Q40R_pos.ne']; ring
        _ = (47 * Real.sqrt (B' : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg B')]; norm_num
    have hlin : 50 * ((d : ℝ) / Q40R) ≤ 47 * Real.sqrt (B' : ℝ) := by nlinarith only [hsqR, (by positivity : 0 ≤ 50 * ((d : ℝ) / Q40R)), (by positivity : 0 ≤ 47 * Real.sqrt (B' : ℝ))]
    rw [hdR] at hlin; linarith

end Buthe.Opt.MidRange1e8.SieveSoundBase
