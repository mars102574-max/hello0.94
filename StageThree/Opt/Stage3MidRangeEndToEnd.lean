import Opt.Stage3MidRangeKernel
import Opt.Stage3PsiBase
import Opt.FullRHAnalytic
import Opt.Stage3BandlimitedWeighted
import Opt.Stage3ExplicitFormula

/-!
# Mid-Range End-to-End `Buthe.PsiBoundOn 11 2097152` & General Mid-Range Gluing Framework

1. **Complete Soundness Proof of `Stage3MidRangeKernel.checkPsiBitmaskSieve`**:
   - Exact 32-bit SWAR popcount soundness (`pop32_sound`, `popPow2_sound`);
   - Geometric-series odd-multiple bitmask sieve soundness (`oddMultMaskSeg_testBit`,
     `buildSegCompMask_testBit`, `smallCompMask4096_prime`);
   - 4-term sound Q40 interval logarithm step (`logStep40_sound`, `nextLog40_sound`);
   - Exact prime/higher-prime-power initialization (`initSmall4096_sound`);
   - Monotone block-sandwich soundness (`psiBoundOn_of_block_bounds`, `stepLeaf_sound`,
     `walkTree_sound`, `runOneSegment_sound`, `runSegmentsAux_sound`,
     `checkPsiBitmaskSieve_sound`).
2. **Closed Unconditional Theorems Extending `Stage3PsiBase.psiBoundOn_11_10000` by `209×`**:
   - `psiBoundOn_10000_2097152 : Buthe.PsiBoundOn 10000 2097152`
   - `psiBoundOn_11_2097152 : Buthe.PsiBoundOn 11 2097152`
   - `psiBoundOn_11_2000000 : Buthe.PsiBoundOn 11 2000000`
   - `psiBoundOn_11_1000000 : Buthe.PsiBoundOn 11 1000000`
3. **General Reusable Mid-Range Gluing Theorems (for `(2 × 10^6, 10^{18}]`)**:
   - `psiBoundOn_midRange_of_gvBandlimited_OAI_RH` (grouped `MidErrBand` + pointwise-coupled
     `bernPos`/`bernNeg` + tunable `H` for arbitrary `[lo, hi]`);
   - `psiBoundOn_midRange_localFloor_OAI_RH` (elementary rational static shift variant);
   - `psiBoundOn_midRange_of_hann_OAI_RH` (Hann explicit-formula bridge for low/mid decades);
   - `psiBoundOn_chain` and `psiBoundOn_11_of_after_base` (seamless multi-decade chaining).

ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`, ZERO warnings.
-/

namespace Buthe.Opt.Stage3MidRangeEndToEnd

open Buthe ArithmeticFunction
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
open Buthe.Opt.Stage3MidRangeKernel
open Buthe.Opt.FullRHAnalytic
open Buthe.Opt.Stage3Bandlimited
open Buthe.Opt.Stage3BandlimitedFormula
open Buthe.Opt.Stage3BandlimitedMain
open Buthe.Opt.Stage3BandlimitedWeighted
open Buthe.Opt.Stage3Perron
open Buthe.Opt.Stage3ContourBounds
open Buthe.Opt.Stage3ExplicitFormula

set_option maxRecDepth 262144
set_option maxHeartbeats 400000

private abbrev Q40R : ℝ := (Q40N : ℝ)

private theorem Q40R_pos : (0 : ℝ) < Q40R := by
  unfold Q40R Q40N; norm_num

private theorem Q40R_eq : Q40R = (2 : ℝ) ^ 40 := by
  unfold Q40R Q40N; norm_num

private theorem nat_land_eq_and (a b : ℕ) : Nat.land a b = a &&& b := rfl
private theorem nat_lor_eq_or (a b : ℕ) : Nat.lor a b = a ||| b := rfl
private theorem nat_shiftLeft_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
private theorem nat_shiftRight_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem nat_land_one (n : ℕ) : Nat.land n 1 = n % 2 := by
  rw [nat_land_eq_and, Nat.and_one_is_mod]

/-! ### 1. Exact 32-Bit SWAR Popcount & `popPow2` Soundness -/

private def bitCount (k w : ℕ) : ℕ :=
  (Finset.range k).sum fun j => if w.testBit j then 1 else 0

private def swar1 (b : ℕ) : ℕ :=
  (b &&& 85) + ((b >>> 1) &&& 85)

private def swar2 (b : ℕ) : ℕ :=
  let s1 := swar1 b
  (s1 &&& 51) + ((s1 >>> 2) &&& 51)

private def swar3 (b : ℕ) : ℕ :=
  let s2 := swar2 b
  (s2 + (s2 >>> 4)) &&& 15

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
      swar3 b.val = bitCount8 b.val ∧ swar3 b.val ≤ 8 := by
  decide

private theorem testBit_add_mul_pow2 {a b k i : ℕ} (ha : a < 2 ^ k) :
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
    rw [hdiv, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd h2]
    simp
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
  rw [Nat.testBit_and, Nat.testBit_shiftRight,
    show (256 : ℕ) = 2 ^ 8 by norm_num,
    testBit_add_mul_pow2 (k := 8) ha,
    testBit_add_mul_pow2 (k := 8) hm256,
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
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have : (2 ^ 4 : ℕ) = 16 := by norm_num
    rw [this]; omega
  have hsum : (a + 256 * b) + ((a + 256 * b) >>> 4) =
      (a + a / 16 + 16 * (b % 16)) + 256 * (b + (b >>> 4)) := by
    rw [hsh]; ring
  have hlowLt : a + a / 16 + 16 * (b % 16) < 256 := by omega
  rw [hsum, show (256 : ℕ) = 2 ^ 8 by norm_num,
    land_split_pow2 (k := 8) hlowLt (by omega : 15 < 2 ^ 8)]
  congr 1
  have h15 : (15 : ℕ) = 2 ^ 4 - 1 := by norm_num
  rw [h15, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]
  have : (2 ^ 4 : ℕ) = 16 := by norm_num
  rw [this]; omega

private theorem bitCount_add {k m w : ℕ} :
    bitCount (k + m) w = bitCount k w + bitCount m (w >>> k) := by
  unfold bitCount
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.testBit_shiftRight]

private theorem bitCount_mod_two_pow {k m w : ℕ} (h : k ≤ m) :
    bitCount k (w &&& (2 ^ m - 1)) = bitCount k w := by
  unfold bitCount
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j < m := lt_of_lt_of_le (Finset.mem_range.mp hj) h
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
  simp [hjm]

private theorem bitCount_land_two_pow_sub_one {k m w : ℕ} (h : m ≤ k) :
    bitCount k (w &&& (2 ^ m - 1)) = bitCount m w := by
  have hk : k = m + (k - m) := by omega
  rw [hk, bitCount_add, bitCount_mod_two_pow le_rfl]
  have hzero : bitCount (k - m) ((w &&& (2 ^ m - 1)) >>> m) = 0 := by
    unfold bitCount
    refine Finset.sum_eq_zero fun j _ => ?_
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
  set b0 := w0 % 256
  set b1 := (w0 / 256) % 256
  set b2 := (w0 / 65536) % 256
  set b3 := (w0 / 16777216) % 256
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
    dsimp only [b0, b1, b2]
    rw [hd1] at h1
    rw [hd2] at h2
    rw [hb3eq]
    linarith only [h0, h1, h2]
  have hsp0 := swar_byte_spec ⟨b0, hb0⟩
  have hsp1 := swar_byte_spec ⟨b1, hb1⟩
  have hsp2 := swar_byte_spec ⟨b2, hb2⟩
  have hsp3 := swar_byte_spec ⟨b3, hb3⟩
  dsimp only at hsp0 hsp1 hsp2 hsp3
  have hw1 : (w0 &&& 1431655765) + ((w0 >>> 1) &&& 1431655765) =
      swar1 b0 + 256 * (swar1 b1 + 256 * (swar1 b2 + 256 * swar1 b3)) := by
    have hm : (1431655765 : ℕ) = 85 + 256 * (85 + 256 * (85 + 256 * 85)) := by norm_num
    rw [hw0_eq, hm]
    have hL : (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) &&&
          (85 + 256 * (85 + 256 * (85 + 256 * 85))) =
        (b0 &&& 85) + 256 * ((b1 &&& 85) + 256 * ((b2 &&& 85) + 256 * (b3 &&& 85))) := by
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num,
        land_split_pow2 (k := 8) hb0 (by norm_num),
        land_split_pow2 (k := 8) hb1 (by norm_num),
        land_split_pow2 (k := 8) hb2 (by norm_num)]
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
    have hm : (858993459 : ℕ) = 51 + 256 * (51 + 256 * (51 + 256 * 51)) := by norm_num
    have hs0 : swar1 b0 < 256 := Nat.lt_of_le_of_lt hsp0.1 (by norm_num)
    have hs1 : swar1 b1 < 256 := Nat.lt_of_le_of_lt hsp1.1 (by norm_num)
    have hs2 : swar1 b2 < 256 := Nat.lt_of_le_of_lt hsp2.1 (by norm_num)
    rw [hw1, hm]
    have hL : (swar1 b0 + 256 * (swar1 b1 + 256 * (swar1 b2 + 256 * swar1 b3))) &&&
          (51 + 256 * (51 + 256 * (51 + 256 * 51))) =
        (swar1 b0 &&& 51) + 256 * ((swar1 b1 &&& 51) + 256 * ((swar1 b2 &&& 51) + 256 * (swar1 b3 &&& 51))) := by
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num,
        land_split_pow2 (k := 8) hs0 (by norm_num),
        land_split_pow2 (k := 8) hs1 (by norm_num),
        land_split_pow2 (k := 8) hs2 (by norm_num)]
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
    have hm : (252645135 : ℕ) = 15 + 256 * (15 + 256 * (15 + 256 * 15)) := by norm_num
    rw [hw2, hm]
    have hmod1 : (swar2 b1 + 256 * (swar2 b2 + 256 * swar2 b3)) % 16 ≤ 4 := by
      have h256 : 256 = 16 * 16 := by norm_num
      rw [h256, Nat.mul_assoc, Nat.add_mul_mod_self_left]; exact hsp1.2.2.1
    have hmod2 : (swar2 b2 + 256 * swar2 b3) % 16 ≤ 4 := by
      have h256 : 256 = 16 * 16 := by norm_num
      rw [h256, Nat.mul_assoc, Nat.add_mul_mod_self_left]; exact hsp2.2.2.1
    rw [shiftRight4_add_land15_split_byte hsp0.2.1 hmod1,
      shiftRight4_add_land15_split_byte hsp1.2.1 hmod2,
      shiftRight4_add_land15_split_byte hsp2.2.1 hsp3.2.2.1]
    rfl
  set w3 := (w2 + (w2 >>> 4)) &&& 252645135
  have hfinal : ((w3 * 16843009) >>> 24) &&& 63 = swar3 b0 + swar3 b1 + swar3 b2 + swar3 b3 := by
    rw [hw3, show (63 : ℕ) = 2 ^ 6 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
    have hc0 : swar3 b0 ≤ 8 := hsp0.2.2.2.2
    have hc1 : swar3 b1 ≤ 8 := hsp1.2.2.2.2
    have hc2 : swar3 b2 ≤ 8 := hsp2.2.2.2.2
    have hc3 : swar3 b3 ≤ 8 := hsp3.2.2.2.2
    have hpow24 : (2 ^ 24 : ℕ) = 16777216 := by norm_num
    have hpow6 : (2 ^ 6 : ℕ) = 64 := by norm_num
    rw [hpow24, hpow6]
    have hpoly : (swar3 b0 + 256 * (swar3 b1 + 256 * (swar3 b2 + 256 * swar3 b3))) * 16843009 =
        (swar3 b0 + 256 * (swar3 b0 + swar3 b1) + 65536 * (swar3 b0 + swar3 b1 + swar3 b2)) +
        16777216 * ((swar3 b0 + swar3 b1 + swar3 b2 + swar3 b3) +
          64 * (4 * (swar3 b1 + swar3 b2 + swar3 b3 + 256 * (swar3 b2 + swar3 b3 + 256 * swar3 b3)))) := by
      ring
    rw [hpoly]
    have hremLt : swar3 b0 + 256 * (swar3 b0 + swar3 b1) + 65536 * (swar3 b0 + swar3 b1 + swar3 b2) < 16777216 := by
      linarith only [hc0, hc1, hc2]
    have hsumLt : swar3 b0 + swar3 b1 + swar3 b2 + swar3 b3 < 64 := by
      linarith only [hc0, hc1, hc2, hc3]
    rw [Nat.add_mul_div_left _ _ (by norm_num : 0 < 16777216), Nat.div_eq_of_lt hremLt,
      Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsumLt]
  rw [hfinal, hsp0.2.2.2.1, hsp1.2.2.2.1, hsp2.2.2.2.1, hsp3.2.2.2.1,
    bitCount8_eq_bitCount, bitCount8_eq_bitCount, bitCount8_eq_bitCount, bitCount8_eq_bitCount]
  have hbc32 : bitCount 32 w = bitCount 32 w0 := by
    dsimp only [w0]
    rw [show (4294967295 : ℕ) = 2 ^ 32 - 1 by norm_num, bitCount_mod_two_pow le_rfl]
  rw [hbc32, show (32 : ℕ) = 8 + (8 + (8 + 8)) by norm_num,
    bitCount_add, bitCount_add, bitCount_add]
  have h0 : bitCount 8 w0 = bitCount 8 b0 := by
    have : b0 = w0 &&& (2 ^ 8 - 1) := by
      dsimp only [b0]; rw [Nat.and_two_pow_sub_one_eq_mod]
    rw [this, bitCount_mod_two_pow le_rfl]
  have h1 : bitCount 8 (w0 >>> 8) = bitCount 8 b1 := by
    have : b1 = (w0 >>> 8) &&& (2 ^ 8 - 1) := by
      dsimp only [b1]; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    rw [this, bitCount_mod_two_pow le_rfl]
  have h2 : bitCount 8 ((w0 >>> 8) >>> 8) = bitCount 8 b2 := by
    have : b2 = ((w0 >>> 8) >>> 8) &&& (2 ^ 8 - 1) := by
      dsimp only [b2]; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have : (2 ^ 8 : ℕ) = 256 := by norm_num
      rw [this, Nat.div_div_eq_div_mul]
    rw [this, bitCount_mod_two_pow le_rfl]
  have h3 : bitCount 8 (((w0 >>> 8) >>> 8) >>> 8) = bitCount 8 b3 := by
    have : b3 = (((w0 >>> 8) >>> 8) >>> 8) &&& (2 ^ 8 - 1) := by
      dsimp only [b3]; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have : (2 ^ 8 : ℕ) = 256 := by norm_num
      rw [this, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    rw [this, bitCount_mod_two_pow le_rfl]
  rw [h0, h1, h2, h3]; ring

private theorem popPow2_sound : ∀ (e w : ℕ), popPow2 e w = bitCount (2 ^ e) w
  | 0, w => by
    unfold popPow2 bitCount
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton]
    rw [nat_land_one, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one w with h | h <;> simp [h]
  | n + 1, w => by
    unfold popPow2
    by_cases h4 : n ≤ 4
    · simp only [Nat.ble_eq.mpr h4, ite_true]
      have hbits : Nat.shiftLeft 1 (Nat.add n 1) = 2 ^ (n + 1) := by
        rw [nat_add_eq, nat_shiftLeft_mul, one_mul]
      have hmask : Nat.sub (Nat.shiftLeft 1 (2 ^ (n + 1))) 1 = 2 ^ (2 ^ (n + 1)) - 1 := by
        rw [nat_sub_eq, nat_shiftLeft_mul, one_mul]
      have hle32 : 2 ^ (n + 1) ≤ 32 := by
        calc 2 ^ (n + 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 32 := by norm_num
      rw [hbits, hmask, pop32_sound, nat_land_eq_and, bitCount_land_two_pow_sub_one hle32]
    · have hf : Nat.ble n 4 = false :=
        Bool.eq_false_iff.mpr fun hc => h4 (Nat.le_of_ble_eq_true hc)
      simp only [hf, Bool.false_eq_true, ite_false]
      rw [nat_add_eq, popPow2_sound n, popPow2_sound n]
      have hhalf : Nat.shiftLeft 1 n = 2 ^ n := by rw [nat_shiftLeft_mul, one_mul]
      have hmask : Nat.sub (Nat.shiftLeft 1 (2 ^ n)) 1 = 2 ^ (2 ^ n) - 1 := by
        rw [nat_sub_eq, nat_shiftLeft_mul, one_mul]
      rw [hhalf, hmask, nat_land_eq_and, nat_shiftRight_eq, bitCount_mod_two_pow le_rfl,
        show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by rw [pow_succ]; ring, bitCount_add]

/-! ### 2. Geometric-Series Odd-Multiple GMP Bitmask Sieve Soundness -/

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
    rw [hdiv, Nat.add_comm, Nat.mul_comm]
    have h1lt : 1 < 2 ^ d := Nat.one_lt_two_pow hd.ne'
    rw [testBit_add_mul_pow2 h1lt]
    by_cases hjd : j < d
    · simp only [hjd, ite_true]
      by_cases hj0 : j = 0
      · subst hj0
        have hpos : 0 < (cnt + 1) * d := Nat.mul_pos (Nat.succ_pos _) hd
        simp [hpos]
      · have htb : (1 : ℕ).testBit j = false :=
          Bool.eq_false_iff.mpr (Nat.testBit_one_eq_true_iff_self_eq_zero.not.mpr hj0)
        have hmod : j % d ≠ 0 := by rw [Nat.mod_eq_of_lt hjd]; exact hj0
        simp [htb, hmod]
    · simp only [hjd, ite_false, hbit]
      congr 1
      have hge : d ≤ j := by omega
      have hmodEq : (j - d) % d = j % d := by
        have hsub : j - d + d = j := Nat.sub_add_cancel hge
        conv_rhs => rw [← hsub]
        rw [Nat.add_mod_right]
      have hltEq : j - d < cnt * d ↔ j < (cnt + 1) * d := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      simp only [hmodEq, hltEq]

private theorem oddMultMaskSeg_testBit {segStart mBits d j : ℕ}
    (hEven : segStart % 2 = 0) (hd3 : 3 ≤ d) (hdOdd : d % 2 = 1) (hj : j < mBits) :
    (oddMultMaskSeg segStart mBits d).testBit j = true ↔
      d * d ≤ segStart + 2 * j + 1 ∧ d ∣ (segStart + 2 * j + 1) := by
  unfold oddMultMaskSeg
  have hdLt3 : Nat.blt d 3 = false := Bool.eq_false_iff.mpr fun h => by have := Nat.blt_eq.mp h; omega
  have hdLand : Nat.beq (Nat.land d 1) 0 = false := by
    rw [nat_land_one, hdOdd]; rfl
  have hm0 : Nat.beq mBits 0 = false := Bool.eq_false_iff.mpr fun h => by
    have := Nat.eq_of_beq_eq_true h; omega
  simp only [hdLt3, hdLand, hm0, Bool.or_self, Bool.false_eq_true, ite_false]
  set d2 := Nat.mul d d
  set s1 := Nat.add segStart 1
  set minVal := if Nat.ble d2 s1 then s1 else d2
  have hminVal : minVal = max (d * d) (segStart + 1) := by
    dsimp only [minVal, d2, s1]
    simp only [nat_mul_eq, nat_add_eq]
    by_cases h : d * d ≤ segStart + 1
    · simp only [Nat.ble_eq.mpr h, ite_true, max_eq_right h]
    · have hf : Nat.ble (d * d) (segStart + 1) = false :=
        Bool.eq_false_iff.mpr fun hc => h (Nat.le_of_ble_eq_true hc)
      simp only [hf, Bool.false_eq_true, ite_false, max_eq_left (Nat.le_of_not_ge h)]
  set q0 := Nat.div (Nat.add minVal (Nat.sub d 1)) d
  have hq0_ge : minVal ≤ q0 * d := by
    dsimp only [q0]
    rw [nat_div_eq, nat_add_eq, nat_sub_eq]
    have hdm := Nat.div_add_mod (minVal + (d - 1)) d
    have hmlt := Nat.mod_lt (minVal + (d - 1)) (by omega : 0 < d)
    have hd1 : d - 1 + 1 = d := by omega
    nlinarith
  have hq0_min : ∀ k : ℕ, minVal ≤ k * d → q0 ≤ k := by
    intro k hk
    dsimp only [q0]
    rw [nat_div_eq, nat_add_eq, nat_sub_eq]
    have hd1 : d - 1 + 1 = d := by omega
    have hlt : minVal + (d - 1) < (k + 1) * d := by nlinarith
    have := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] : minVal + (d - 1) < d * (k + 1))
    omega
  set q := if Nat.beq (Nat.land q0 1) 0 then Nat.add q0 1 else q0
  have hqOdd : q % 2 = 1 := by
    dsimp only [q]
    rw [nat_land_one]
    by_cases h : q0 % 2 = 0
    · simp only [Nat.beq_eq.mpr h, ite_true, nat_add_eq]; omega
    · have hf : Nat.beq (q0 % 2) 0 = false :=
        Bool.eq_false_iff.mpr fun hc => h (Nat.eq_of_beq_eq_true hc)
      simp only [hf, Bool.false_eq_true, ite_false]; omega
  have hq_ge : q0 ≤ q := by
    dsimp only [q]
    split_ifs
    · rw [nat_add_eq]; omega
    · exact le_rfl
  have hq_min_odd : ∀ k : ℕ, k % 2 = 1 → minVal ≤ k * d → q ≤ k := by
    intro k hkOdd hk
    have hq0k : q0 ≤ k := hq0_min k hk
    dsimp only [q]
    rw [nat_land_one]
    by_cases h : q0 % 2 = 0
    · simp only [Nat.beq_eq.mpr h, ite_true, nat_add_eq]; omega
    · have hf : Nat.beq (q0 % 2) 0 = false :=
        Bool.eq_false_iff.mpr fun hc => h (Nat.eq_of_beq_eq_true hc)
      simp only [hf, Bool.false_eq_true, ite_false]; exact hq0k
  set firstOdd := Nat.mul q d
  have hfirstGe : minVal ≤ firstOdd := by
    dsimp only [firstOdd]; rw [nat_mul_eq]
    exact hq0_ge.trans (Nat.mul_le_mul_right d hq_ge)
  have hfirstOdd : firstOdd % 2 = 1 := by
    dsimp only [firstOdd]; rw [nat_mul_eq, Nat.mul_mod, hqOdd, hdOdd]
  have hs1Le : segStart + 1 ≤ firstOdd := (le_max_right _ _).trans (hminVal ▸ hfirstGe)
  have hd2Le : d * d ≤ firstOdd := (le_max_left _ _).trans (hminVal ▸ hfirstGe)
  set j0 := Nat.shiftRight (Nat.sub firstOdd s1) 1
  have hj0_eq : firstOdd = segStart + 2 * j0 + 1 := by
    dsimp only [j0, s1]
    rw [nat_shiftRight_div, nat_sub_eq, nat_add_eq]; omega
  set n := segStart + 2 * j + 1
  have hnOdd : n % 2 = 1 := by dsimp only [n]; omega
  by_cases hmJ0 : mBits ≤ j0
  · simp only [Nat.ble_eq.mpr hmJ0, ite_true, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨hd2n, hdvd⟩
    obtain ⟨k, hk⟩ := hdvd
    have hkOdd : k % 2 = 1 := by
      have : (d * k) % 2 = 1 := hk ▸ hnOdd
      rw [Nat.mul_mod, hdOdd] at this; omega
    have hminLe : minVal ≤ k * d := by
      rw [hminVal, Nat.mul_comm k d, ← hk]
      exact max_le hd2n (by dsimp only [n]; omega)
    have hqk : q ≤ k := hq_min_odd k hkOdd hminLe
    have hfn : firstOdd ≤ n := by
      dsimp only [firstOdd]; rw [nat_mul_eq, hk, Nat.mul_comm]
      exact Nat.mul_le_mul_left d hqk
    omega
  · have hbleF : Nat.ble mBits j0 = false :=
      Bool.eq_false_iff.mpr fun hc => hmJ0 (Nat.le_of_ble_eq_true hc)
    simp only [hbleF, Bool.false_eq_true, ite_false]
    set cnt := Nat.add (Nat.div (Nat.sub (Nat.sub mBits 1) j0) d) 1
    set geo := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul cnt d)) 1)
                       (Nat.sub (Nat.shiftLeft 1 d) 1)
    have hgeoEq : geo = (2 ^ (cnt * d) - 1) / (2 ^ d - 1) := by
      dsimp only [geo]
      rw [nat_div_eq, nat_sub_eq, nat_sub_eq, nat_shiftLeft_mul, nat_shiftLeft_mul,
        nat_mul_eq, one_mul, one_mul]
    have hgeoBit := (geoMask_spec (by omega : 0 < d) cnt).2
    rw [nat_shiftLeft_eq, Nat.testBit_shiftLeft, hgeoEq, hgeoBit]
    simp only [ge_iff_le, decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · rintro ⟨hj0j, _, hmod0⟩
      have hdvdDiff : d ∣ (j - j0) := Nat.dvd_of_mod_eq_zero hmod0
      obtain ⟨t, ht⟩ := hdvdDiff
      have hnEq : n = firstOdd + 2 * (j - j0) := by dsimp only [n]; omega
      have hdvdN : d ∣ n := by
        rw [hnEq, ht]
        refine dvd_add ?_ ⟨2 * t, by ring⟩
        dsimp only [firstOdd]; rw [nat_mul_eq]; exact ⟨q, by ring⟩
      exact ⟨hd2Le.trans (by omega), hdvdN⟩
    · rintro ⟨hd2n, hdvd⟩
      obtain ⟨k, hk⟩ := hdvd
      have hkOdd : k % 2 = 1 := by
        have : (d * k) % 2 = 1 := hk ▸ hnOdd
        rw [Nat.mul_mod, hdOdd] at this; omega
      have hminLe : minVal ≤ k * d := by
        rw [hminVal, Nat.mul_comm k d, ← hk]
        exact max_le hd2n (by dsimp only [n]; omega)
      have hqk : q ≤ k := hq_min_odd k hkOdd hminLe
      have hfn : firstOdd ≤ n := by
        dsimp only [firstOdd]; rw [nat_mul_eq, hk, Nat.mul_comm]
        exact Nat.mul_le_mul_left d hqk
      have hj0j : j0 ≤ j := by dsimp only [n] at hfn; omega
      have hltCnt : j - j0 < cnt * d := by
        dsimp only [cnt]
        rw [nat_add_eq, nat_div_eq, nat_sub_eq, nat_sub_eq]
        have hdm := Nat.div_add_mod (mBits - 1 - j0) d
        have hmlt := Nat.mod_lt (mBits - 1 - j0) (by omega : 0 < d)
        have hle : j - j0 ≤ mBits - 1 - j0 := by omega
        nlinarith
      have hmod0 : (j - j0) % d = 0 := by
        have h2diff : 2 * (j - j0) = d * (k - q) := by
          have h1 : firstOdd = d * q := by dsimp only [firstOdd]; rw [nat_mul_eq, Nat.mul_comm]
          have h2 : n = d * k := hk
          have h3 : n - firstOdd = 2 * (j - j0) := by dsimp only [n]; omega
          rw [← h3, h2, h1, Nat.mul_sub]
        have hdvd2 : d ∣ 2 * (j - j0) := ⟨k - q, h2diff⟩
        have hcop : Nat.Coprime d 2 := by
          rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr hdOdd
        exact Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left hdvd2)
      exact ⟨hj0j, hltCnt, hmod0⟩

private theorem buildSegCompMask_testBit {segStart mBits j : ℕ}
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

private theorem buildAllOddMaskAux_testBit {mBits j : ℕ} (hj : j < mBits) :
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

private theorem odd_prime_iff_no_odd_dvd {n : ℕ} (hn3 : 3 ≤ n) (hnOdd : n % 2 = 1) :
    n.Prime ↔ ∀ d : ℕ, 3 ≤ d → d % 2 = 1 → d * d ≤ n → ¬ (d ∣ n) := by
  constructor
  · intro hp d hd3 _ hd2 hdvd
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
    · omega
    · nlinarith
  · intro hno
    refine Nat.prime_def_lt'.mpr ⟨by omega, fun m hm2 hmn hm => ?_⟩
    set p := n.minFac
    have hpP : p.Prime := Nat.minFac_prime (by omega)
    have hpDvd : p ∣ n := Nat.minFac_dvd n
    have hpSq : p * p ≤ n := by
      have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
      have hqDvd : n / m ∣ n := Nat.div_dvd_of_dvd hm
      have hq2 : 2 ≤ n / m := by
        have h1 : 1 < n / m := by nlinarith
        omega
      have hpLeM : p ≤ m := Nat.minFac_le_of_dvd hm2 hm
      have hpLeQ : p ≤ n / m := Nat.minFac_le_of_dvd hq2 hqDvd
      calc p * p ≤ m * (n / m) := Nat.mul_le_mul hpLeM hpLeQ
        _ = n := hmul
    have hpOdd : p % 2 = 1 := by
      by_contra h
      have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      have h2n : 2 ∣ n := h2p.trans hpDvd
      have := Nat.mod_eq_zero_of_dvd h2n
      omega
    have hp3 : 3 ≤ p := by have := hpP.two_le; omega
    exact hno p hp3 hpOdd hpSq hpDvd

private theorem smallCompMask4096_prime {n : ℕ} (hn3 : 3 ≤ n) (hnLe : n ≤ 4095) (hnOdd : n % 2 = 1) :
    smallCompMask4096.testBit (n / 2) = false ↔ n.Prime := by
  have hj : n / 2 < 2048 := by omega
  have h2j : 2 * (n / 2) + 1 = n := by omega
  have htb := buildAllOddMaskAux_testBit hj 31 3 0 (by omega) (by omega)
  rw [h2j, Nat.zero_testBit] at htb
  rw [show smallCompMask4096 = buildAllOddMaskAux 2048 31 3 0 from rfl,
    Bool.eq_false_iff, ne_eq, htb, odd_prime_iff_no_odd_dvd hn3 hnOdd]
  simp only [Bool.false_eq_true, false_or, not_exists, not_and]
  constructor
  · intro h d hd3 hdOdd hd2 hdvd
    have hd63 : d ≤ 63 := by nlinarith
    have hk : (d - 3) / 2 < 31 := by omega
    have hdeq : 3 + 2 * ((d - 3) / 2) = d := by omega
    exact h ((d - 3) / 2) hk (hdeq.symm ▸ hd2) (hdeq.symm ▸ hdvd)
  · intro h k hk h1 h2
    exact h (3 + 2 * k) (by omega) (by omega) h1 h2

/-! ### 3. 4-Term Sound Q40 Interval Log Step (`logStep40_sound`, `nextLog40_sound`) -/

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
        have hp2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const 2)
        have hp3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
          simpa using ((hasDerivAt_pow 3 t).div_const 3)
        have hp4 : HasDerivAt (fun s : ℝ => s ^ 4 / 4) (t ^ 3) t := by
          simpa using ((hasDerivAt_pow 4 t).div_const 4)
        exact (((hasDerivAt_id t).sub hp2).add hp3).sub hp4
      convert h1.sub h2 using 1
      field_simp [ht1]; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hderiv t (interior_subset ht)).deriv]
          have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
          positivity)
    have h0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
    simp only [f, add_zero, Real.log_one, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_div, sub_zero, add_zero] at h0
    linarith
  · let g : ℝ → ℝ := fun t => (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t ^ 3 / (1 + t)) t := by
      intro t ht
      have ht1 : (1 + t : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log ht1
      have h2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3)
          (1 - t + t ^ 2) t := by
        have hp2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const 2)
        have hp3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
          simpa using ((hasDerivAt_pow 3 t).div_const 3)
        exact ((hasDerivAt_id t).sub hp2).add hp3
      convert h2.sub h1 using 1
      field_simp [ht1]; ring
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hderiv t (interior_subset ht)).deriv]
          have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
          positivity)
    have h0 : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
    simp only [g, add_zero, Real.log_one, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_div, sub_zero, add_zero] at h0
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
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hba), Nat.cast_zero, zero_div]
    linarith

private theorem nat_div_le_real_div (a d : ℕ) (hd : 0 < d) :
    ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]
  exact_mod_cast Nat.div_mul_le_self a d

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
    rw [nat_shiftRight_div, nat_mul_eq]
    have hq : ((2 ^ 40 : ℕ) : ℝ) = Q40R := by unfold Q40R Q40N; norm_num
    rw [← hq]
    exact nat_div_le_real_div (a * b) (2 ^ 40) (by positivity)
  have h2 : ((Nat.shiftRight (Nat.mul a b) 40 : ℕ) : ℝ) / Q40R ≤
      ((a : ℝ) / Q40R) * ((b : ℝ) / Q40R) := by
    have := div_le_div_of_nonneg_right h1 Q40R_pos.le
    refine this.trans_eq ?_; rw [Nat.cast_mul]; ring
  have ha0 : 0 ≤ (a : ℝ) / Q40R := div_nonneg (Nat.cast_nonneg _) Q40R_pos.le
  have hb0 : 0 ≤ (b : ℝ) / Q40R := div_nonneg (Nat.cast_nonneg _) Q40R_pos.le
  exact h2.trans (mul_le_mul ha hb hb0 hx)

private theorem q40_mul_shiftRight_add_one_ge {a b : ℕ} {x y : ℝ}
    (ha : x ≤ (a : ℝ) / Q40R) (hb : y ≤ (b : ℝ) / Q40R) (_hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ≤ ((Nat.add (Nat.shiftRight (Nat.mul a b) 40) 1 : ℕ) : ℝ) / Q40R := by
  have h1 : ((a * b : ℕ) : ℝ) / Q40R ≤ ((Nat.add (Nat.shiftRight (Nat.mul a b) 40) 1 : ℕ) : ℝ) := by
    rw [nat_add_eq, nat_shiftRight_div, nat_mul_eq, Q40R_eq]
    have hlt : a * b < (a * b / 2 ^ 40 + 1) * 2 ^ 40 := by
      have hdm := Nat.div_add_mod (a * b) (2 ^ 40)
      have hmlt := Nat.mod_lt (a * b) (by positivity : 0 < 2 ^ 40)
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hlt.le
  have h2 : ((a : ℝ) / Q40R) * ((b : ℝ) / Q40R) ≤
      ((Nat.add (Nat.shiftRight (Nat.mul a b) 40) 1 : ℕ) : ℝ) / Q40R := by
    have := div_le_div_of_nonneg_right h1 Q40R_pos.le
    refine le_trans ?_ this
    rw [Nat.cast_mul]; ring_nf; exact le_rfl
  have ha0 : 0 ≤ (a : ℝ) / Q40R := div_nonneg (Nat.cast_nonneg _) Q40R_pos.le
  exact (mul_le_mul ha hb hy ha0).trans h2

private theorem logStep40_sound {lgLo lgHi B W : ℕ} (hB : 0 < B)
    (hLo : (lgLo : ℝ) / Q40R ≤ Real.log (B : ℝ))
    (hHi : Real.log (B : ℝ) ≤ (lgHi : ℝ) / Q40R) :
    ((logStep40 lgLo lgHi B W).lo : ℝ) / Q40R ≤ Real.log ((B + W : ℕ) : ℝ) ∧
    Real.log ((B + W : ℕ) : ℝ) ≤ ((logStep40 lgLo lgHi B W).hi : ℝ) / Q40R := by
  unfold logStep40
  dsimp only
  have hBR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  set u : ℝ := (W : ℝ) / (B : ℝ)
  have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hBR.le
  have hlogEq : Real.log ((B + W : ℕ) : ℝ) = Real.log (B : ℝ) + Real.log (1 + u) := by
    have hmul : ((B + W : ℕ) : ℝ) = (B : ℝ) * (1 + u) := by
      dsimp only [u]; push_cast; field_simp [hBR.ne']
    rw [hmul, Real.log_mul hBR.ne' (by linarith)]
  have hlogNN : 0 ≤ Real.log ((B + W : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ B + W by omega))
  set uLo := Nat.div (Nat.shiftLeft W 40) B
  set uHi := Nat.add uLo 1
  have huLo : (uLo : ℝ) / Q40R ≤ u := by
    have h1 : (uLo : ℝ) ≤ ((W * 2 ^ 40 : ℕ) : ℝ) / (B : ℝ) := by
      dsimp only [uLo]; rw [nat_div_eq, nat_shiftLeft_mul]
      exact nat_div_le_real_div (W * 2 ^ 40) B hB
    have h2 := div_le_div_of_nonneg_right h1 Q40R_pos.le
    refine h2.trans_eq ?_
    dsimp only [u]
    have hq : ((2 ^ 40 : ℕ) : ℝ) = Q40R := by unfold Q40R Q40N; norm_num
    rw [Nat.cast_mul, hq]; field_simp [hBR.ne', Q40R_pos.ne']
  have huHi : u ≤ (uHi : ℝ) / Q40R := by
    have h1 : ((W * 2 ^ 40 : ℕ) : ℝ) / (B : ℝ) ≤ (uHi : ℝ) := by
      dsimp only [uHi, uLo]; rw [nat_add_eq, nat_div_eq, nat_shiftLeft_mul]
      have hlt : W * 2 ^ 40 < (W * 2 ^ 40 / B + 1) * B := by
        have hdm := Nat.div_add_mod (W * 2 ^ 40) B
        have hmlt := Nat.mod_lt (W * 2 ^ 40) hB
        nlinarith
      rw [div_le_iff₀ hBR]; exact_mod_cast hlt.le
    have h2 := div_le_div_of_nonneg_right h1 Q40R_pos.le
    refine le_trans ?_ h2
    dsimp only [u]
    have hq : ((2 ^ 40 : ℕ) : ℝ) = Q40R := by unfold Q40R Q40N; norm_num
    rw [Nat.cast_mul, hq]; field_simp [hBR.ne', Q40R_pos.ne']
    exact le_rfl
  set u2Lo := Nat.shiftRight (Nat.mul uLo uLo) 40
  set u2Hi := Nat.add (Nat.shiftRight (Nat.mul uHi uHi) 40) 1
  have hu2Lo : (u2Lo : ℝ) / Q40R ≤ u ^ 2 := by
    rw [sq]; exact q40_mul_shiftRight_le huLo huLo hu0
  have hu2Hi : u ^ 2 ≤ (u2Hi : ℝ) / Q40R := by
    rw [sq]; exact q40_mul_shiftRight_add_one_ge huHi huHi hu0 hu0
  set u3Lo := Nat.shiftRight (Nat.mul u2Lo uLo) 40
  set u3Hi := Nat.add (Nat.shiftRight (Nat.mul u2Hi uHi) 40) 1
  have hu3Lo : (u3Lo : ℝ) / Q40R ≤ u ^ 3 := by
    rw [show u ^ 3 = u ^ 2 * u by ring]
    exact q40_mul_shiftRight_le hu2Lo huLo (sq_nonneg u)
  have hu3Hi : u ^ 3 ≤ (u3Hi : ℝ) / Q40R := by
    rw [show u ^ 3 = u ^ 2 * u by ring]
    exact q40_mul_shiftRight_add_one_ge hu2Hi huHi (sq_nonneg u) hu0
  set u4Hi := Nat.add (Nat.shiftRight (Nat.mul u2Hi u2Hi) 40) 1
  have hu4Hi : u ^ 4 ≤ (u4Hi : ℝ) / Q40R := by
    rw [show u ^ 4 = u ^ 2 * u ^ 2 by ring]
    exact q40_mul_shiftRight_add_one_ge hu2Hi hu2Hi (sq_nonneg u) (sq_nonneg u)
  have h3Lo : ((Nat.div u3Lo 3 : ℕ) : ℝ) / Q40R ≤ u ^ 3 / 3 := by
    rw [nat_div_eq]
    have h1 := div_le_div_of_nonneg_right (nat_div_le_real_div u3Lo 3 (by omega)) Q40R_pos.le
    calc ((u3Lo / 3 : ℕ) : ℝ) / Q40R ≤ ((u3Lo : ℝ) / 3) / Q40R := by simpa using h1
      _ = ((u3Lo : ℝ) / Q40R) / 3 := by ring
      _ ≤ u ^ 3 / 3 := by linarith
  have h3Hi : u ^ 3 / 3 ≤ ((Nat.div (Nat.add u3Hi 2) 3 : ℕ) : ℝ) / Q40R := by
    rw [nat_div_eq, nat_add_eq]
    have h1 := div_le_div_of_nonneg_right (real_div_le_nat_div_add u3Hi 3 (by omega)) Q40R_pos.le
    calc u ^ 3 / 3 ≤ ((u3Hi : ℝ) / Q40R) / 3 := by linarith
      _ = ((u3Hi : ℝ) / 3) / Q40R := by ring
      _ ≤ (((u3Hi + 2) / 3 : ℕ) : ℝ) / Q40R := by simpa using h1
  have h2Lo : ((Nat.shiftRight u2Lo 1 : ℕ) : ℝ) / Q40R ≤ u ^ 2 / 2 := by
    rw [nat_shiftRight_div]
    have h1 := div_le_div_of_nonneg_right (nat_div_le_real_div u2Lo 2 (by omega)) Q40R_pos.le
    calc ((u2Lo / 2 : ℕ) : ℝ) / Q40R ≤ ((u2Lo : ℝ) / 2) / Q40R := by simpa using h1
      _ = ((u2Lo : ℝ) / Q40R) / 2 := by ring
      _ ≤ u ^ 2 / 2 := by linarith
  have h2Hi : u ^ 2 / 2 ≤ ((Nat.shiftRight (Nat.add u2Hi 1) 1 : ℕ) : ℝ) / Q40R := by
    rw [nat_shiftRight_div, nat_add_eq]
    have h1 := div_le_div_of_nonneg_right (real_div_le_nat_div_add u2Hi 2 (by omega)) Q40R_pos.le
    calc u ^ 2 / 2 ≤ ((u2Hi : ℝ) / Q40R) / 2 := by linarith
      _ = ((u2Hi : ℝ) / 2) / Q40R := by ring
      _ ≤ (((u2Hi + 1) / 2 : ℕ) : ℝ) / Q40R := by simpa using h1
  have h4Hi : u ^ 4 / 4 ≤ ((Nat.shiftRight (Nat.add u4Hi 3) 2 : ℕ) : ℝ) / Q40R := by
    rw [nat_shiftRight_div, nat_add_eq]
    have h1 := div_le_div_of_nonneg_right (real_div_le_nat_div_add u4Hi 4 (by omega)) Q40R_pos.le
    calc u ^ 4 / 4 ≤ ((u4Hi : ℝ) / Q40R) / 4 := by linarith
      _ = ((u4Hi : ℝ) / 4) / Q40R := by ring
      _ ≤ (((u4Hi + 3) / 4 : ℕ) : ℝ) / Q40R := by simpa using h1
  obtain ⟨hLogLo, hLogHi⟩ := log_one_add_bounds hu0
  constructor
  · refine nat_sub_div_le_of_sub_le hlogNN ?_
    rw [hlogEq]
    simp only [nat_add_eq, Nat.cast_add, add_div]
    linarith
  · refine sub_le_nat_sub_div ?_
    rw [hlogEq]
    simp only [nat_add_eq, Nat.cast_add, add_div]
    linarith

private theorem midSmallLog96_step {p lgP n : ℕ} (hp : 2 ≤ p) (hn : p ≤ n)
    (hdiv : n % p = 0) (hlgP : |(lgP : ℝ) / Q96R - Real.log p| ≤ 1 / Q96R)
    {acc k : ℕ} (hacc : |(acc : ℝ) / Q96R - Real.log (n / p : ℕ)| ≤ (k : ℝ) / Q96R) :
    |((Nat.add lgP acc : ℕ) : ℝ) / Q96R - Real.log n| ≤ ((k + 1 : ℕ) : ℝ) / Q96R := by
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
  have hqPos : 0 < n / p := Nat.div_pos hn (by omega)
  have hlog : Real.log (n : ℝ) = Real.log (p : ℝ) + Real.log ((n / p : ℕ) : ℝ) := by
    have hnEq : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) := by exact_mod_cast hmul.symm
    rw [hnEq, Real.log_mul (by exact_mod_cast (show 0 < p by omega) |>.ne') (by exact_mod_cast hqPos.ne')]
  rw [nat_add_eq, Nat.cast_add, add_div, hlog]
  have hsp : (lgP : ℝ) / Q96R + (acc : ℝ) / Q96R - (Real.log p + Real.log (n / p : ℕ)) =
      ((lgP : ℝ) / Q96R - Real.log p) + ((acc : ℝ) / Q96R - Real.log (n / p : ℕ)) := by ring
  rw [hsp, Nat.cast_add, Nat.cast_one, add_div]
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
      have hrec : ∀ p : ℕ, 2 ≤ p → n % p = 0 →
          1 ≤ n / p ∧ n / p ≤ 32 ∧ n / p ≤ 2 ^ fuel := by
        intro p hp hd
        have hpn : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hd)
        refine ⟨Nat.div_pos hpn (by omega), (Nat.div_le_self n p).trans hn32, ?_⟩
        have h2 : 2 * (n / p) ≤ n := by
          calc 2 * (n / p) ≤ p * (n / p) := Nat.mul_le_mul_right _ hp
            _ = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
        have hpow' : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      have hvc := verifiedQ96Consts
      by_cases h2 : Nat.beq (Nat.land n 1) 0 = true
      · simp only [h2, ite_true]
        have hm2 : n % 2 = 0 := by
          have := Nat.eq_of_beq_eq_true h2; rwa [nat_land_one] at this
        have hsr : Nat.shiftRight n 1 = n / 2 := by rw [nat_shiftRight_div]; rfl
        rw [hsr]
        have ⟨a, b, c⟩ := hrec 2 (by omega) hm2
        exact midSmallLog96_step (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm2)) hm2 hvc.log2
          (midSmallLog96_spec fuel (n / 2) a b c)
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
                                k % 13 = 0 ∨ k % 17 = 0 ∨ k % 19 = 0 ∨ k % 23 = 0 ∨ k % 29 = 0 ∨ k % 31 = 0 := by
                              decide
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

private theorem nextLog40_sound {n prevLo prevHi : ℕ} (hn : 2 ≤ n)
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
          rw [nat_shiftRight_div, nat_sub_eq]
          have hcast : ((2 ^ 56 : ℕ) : ℝ) = (2 : ℝ) ^ 56 := by norm_num
          rw [← hcast]
          exact nat_div_le_real_div (lg96 - 6) (2 ^ 56) (by positivity)
        have h1 := div_le_div_of_nonneg_right hdiv Q40R_pos.le
        have h2 : (((lg96 - 6 : ℕ) : ℝ) / (2 : ℝ) ^ 56) / Q40R = (lg96 : ℝ) / Q96R - 6 / Q96R := by
          rw [Nat.cast_sub h6, hq96]; push_cast; ring
        rw [h2] at h1
        linarith [(abs_le.mp hsp).2]
      · rw [nat_sub_eq, Nat.sub_eq_zero_of_le (by omega), nat_shiftRight_eq, Nat.zero_shiftRight,
          Nat.cast_zero, zero_div]
        exact hlogNN
    · have hdiv : ((lg96 + 6 : ℕ) : ℝ) / (2 : ℝ) ^ 56 ≤ ((Nat.add (Nat.shiftRight (Nat.add lg96 6) 56) 1 : ℕ) : ℝ) := by
        rw [nat_add_eq, nat_shiftRight_div, nat_add_eq]
        have hlt : lg96 + 6 < ((lg96 + 6) / 2 ^ 56 + 1) * 2 ^ 56 := by
          have hdm := Nat.div_add_mod (lg96 + 6) (2 ^ 56)
          have hmlt := Nat.mod_lt (lg96 + 6) (by positivity : 0 < 2 ^ 56)
          nlinarith
        rw [div_le_iff₀ h256]; exact_mod_cast hlt.le
      have h1 := div_le_div_of_nonneg_right hdiv Q40R_pos.le
      have h2 : (((lg96 + 6 : ℕ) : ℝ) / (2 : ℝ) ^ 56) / Q40R = (lg96 : ℝ) / Q96R + 6 / Q96R := by
        rw [Nat.cast_add, hq96]; push_cast; ring
      rw [h2] at h1
      linarith [(abs_le.mp hsp).1]
  · have hble : Nat.ble n 32 = false :=
      Bool.eq_false_iff.mpr fun hc => h32 (Nat.le_of_ble_eq_true hc)
    simp only [hble, Bool.false_eq_true, ite_false]
    have ⟨hLo, hHi⟩ := hprev (by omega)
    have hstep := logStep40_sound (W := 1) (by omega : 0 < n - 1) hLo hHi
    have hsub1 : n - 1 + 1 = n := by omega
    rw [nat_sub_eq]
    simpa only [hsub1] using hstep

/-! ### 4. Exact Initialization Soundness (`initSmall4096_sound`) -/

private def isHigherPP (m : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ m = p ^ k

private theorem isHigherPP_iff_primePow_not_prime {m : ℕ} :
    isHigherPP m ↔ IsPrimePow m ∧ ¬ m.Prime := by
  constructor
  · rintro ⟨p, k, hp, hk2, rfl⟩
    refine ⟨hp.isPrimePow.pow (by omega), ?_⟩
    intro hpr
    have hdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
    rcases hpr.eq_one_or_self_of_dvd p hdvd with h1 | hself
    · exact hp.ne_one h1
    · have h2 : p * p ≤ p ^ k := by
        calc p * p = p ^ 2 := by ring
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      have hp2 := hp.two_le
      nlinarith
  · rintro ⟨hpp, hnp⟩
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, k, hp, hkpos, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra h
      have hk1 : k = 1 := by omega
      subst hk1; simp at hnp; exact hnp hp
    exact ⟨p, k, hp, hk2, rfl⟩

private theorem primePow_minFac {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (p ^ k).minFac = p := by
  refine le_antisymm ?_ ?_
  · exact Nat.minFac_le_of_dvd hp.two_le (dvd_pow_self p (by omega))
  · have hq : (p ^ k).minFac.Prime := Nat.minFac_prime (by
      have := hp.two_le
      have : 2 ≤ p ^ k := le_trans this (Nat.le_self_pow (by omega) p)
      omega)
    have hdvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
    have hdvdP : (p ^ k).minFac ∣ p := hq.dvd_of_dvd_pow hdvd
    rcases hp.eq_one_or_self_of_dvd _ hdvdP with h1 | hself
    · exact absurd h1 hq.ne_one
    · rw [hself]

private theorem vonMangoldt_primePow_eq_log {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Λ (p ^ k) = Real.log (p : ℝ) := by
  rw [vonMangoldt_apply_pow (by omega : k ≠ 0), vonMangoldt_apply_prime hp]

private theorem insertPP_spec (item : PPEntry) :
    ∀ pp : List PPEntry,
      pp.Pairwise (fun a b => a.pk < b.pk) →
      (∀ e ∈ pp, e.pk ≠ item.pk) →
      (insertPP item pp).Pairwise (fun a b => a.pk < b.pk) ∧
      (∀ e, e ∈ insertPP item pp ↔ e = item ∨ e ∈ pp)
  | [], _, _ => by simp [insertPP]
  | hd :: tl, hpw, hne => by
    unfold insertPP
    rw [List.pairwise_cons] at hpw
    by_cases hle : item.pk ≤ hd.pk
    · simp only [Nat.ble_eq.mpr hle, ite_true]
      have hlt : item.pk < hd.pk := lt_of_le_of_ne hle (hne hd (.head _)).symm
      refine ⟨List.pairwise_cons.mpr ⟨fun b hb => ?_, List.pairwise_cons.mpr hpw⟩, fun e => ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hbtl
        · exact hlt
        · exact lt_trans hlt (hpw.1 b hbtl)
      · simp [List.mem_cons]
    · have hf : Nat.ble item.pk hd.pk = false :=
        Bool.eq_false_iff.mpr fun hc => hle (Nat.le_of_ble_eq_true hc)
      simp only [hf, Bool.false_eq_true, ite_false]
      have ⟨hpw', hmem'⟩ := insertPP_spec item tl hpw.2 (fun e he => hne e (.tail _ he))
      refine ⟨List.pairwise_cons.mpr ⟨fun b hb => ?_, hpw'⟩, fun e => ?_⟩
      · rcases (hmem' b).mp hb with rfl | hbtl
        · omega
        · exact hpw.1 b hbtl
      · simp only [List.mem_cons, hmem']; tauto

private noncomputable def psiWithMinFacLt (lim n : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Ioc 0 lim).filter (fun m => m.minFac < n), Λ m

private def ppValid (initLim maxN : ℕ) (P : ℕ → Prop) (pp : List PPEntry) : Prop :=
  pp.Pairwise (fun a b => a.pk < b.pk) ∧
  (∀ e ∈ pp, initLim < e.pk ∧ e.pk ≤ maxN ∧ IsPrimePow e.pk ∧ P e.pk ∧
    (e.lgLo : ℝ) / Q40R ≤ Λ e.pk ∧ Λ e.pk ≤ (e.lgHi : ℝ) / Q40R) ∧
  (∀ m, initLim < m → m ≤ maxN → IsPrimePow m → P m → ∃ e ∈ pp, e.pk = m)

private theorem primePow_lt_pow_succ_iff {p k m : ℕ} (hp : p.Prime) (_hk1 : 1 ≤ k)
    (hm : IsPrimePow m) (hmin : m.minFac = p) :
    m < p ^ (k + 1) ↔ m < p ^ k ∨ m = p ^ k := by
  rw [isPrimePow_nat_iff] at hm
  rcases hm with ⟨q, j, hq, hjpos, rfl⟩
  have hqp : q = p := by rw [← hmin, primePow_minFac hq hjpos]
  rw [hqp]
  have hmono : ∀ a b : ℕ, p ^ a < p ^ b ↔ a < b := fun a b => Nat.pow_lt_pow_iff_right hp.one_lt
  have hinj : ∀ a b : ℕ, p ^ a = p ^ b ↔ a = b := fun a b => (Nat.pow_right_injective hp.two_le).eq_iff
  rw [hmono, hmono, hinj]
  omega

private theorem sum_filter_add_primePow {initLim p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) :
    ∑ m ∈ (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ (k + 1))), Λ m =
      (∑ m ∈ (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ k)), Λ m) +
      (if p ^ k ≤ initLim then Real.log (p : ℝ) else 0) := by
  have hpkPos : 0 < p ^ k := pow_pos hp.pos k
  have hpkMin : (p ^ k).minFac = p := primePow_minFac hp hk1
  have hpkLt : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)
  have hsub : (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ k)) ⊆
      (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ (k + 1))) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
    rcases hm.2 with h | ⟨h1, h2⟩
    · exact ⟨hm.1, Or.inl h⟩
    · exact ⟨hm.1, Or.inr ⟨h1, lt_trans h2 hpkLt⟩⟩
  rw [← Finset.sum_sdiff hsub, add_comm]
  congr 1
  by_cases hle : p ^ k ≤ initLim
  · simp only [hle, ite_true]
    have hmem : p ^ k ∈ ((Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ (k + 1)))) \
        ((Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ k))) := by
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨⟨hpkPos, hle⟩, Or.inr ⟨hpkMin, hpkLt⟩⟩, fun h => by
        rw [hpkMin] at h; rcases h.2 with h1 | ⟨_, h2⟩ <;> omega⟩
    rw [Finset.sum_eq_single (p ^ k)]
    · exact vonMangoldt_primePow_eq_log hp hk1
    · intro m hm hne
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc] at hm
      by_cases hpp : IsPrimePow m
      · exfalso
        rcases hm.1.2 with h1 | ⟨hmin, hlt⟩
        · exact hm.2 ⟨hm.1.1, Or.inl h1⟩
        · rcases (primePow_lt_pow_succ_iff hp hk1 hpp hmin).mp hlt with hlt' | rfl
          · exact hm.2 ⟨hm.1.1, Or.inr ⟨hmin, hlt'⟩⟩
          · exact hne rfl
      · exact vonMangoldt_eq_zero_iff.mpr hpp
    · intro habs; exact absurd hmem habs
  · simp only [hle, ite_false]
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc] at hm
    by_cases hpp : IsPrimePow m
    · exfalso
      rcases hm.1.2 with h1 | ⟨hmin, hlt⟩
      · exact hm.2 ⟨hm.1.1, Or.inl h1⟩
      · rcases (primePow_lt_pow_succ_iff hp hk1 hpp hmin).mp hlt with hlt' | rfl
        · exact hm.2 ⟨hm.1.1, Or.inr ⟨hmin, hlt'⟩⟩
        · exact hle hm.1.1.2
    · exact vonMangoldt_eq_zero_iff.mpr hpp

private theorem addPowersAux_spec {p lgLo lgHi initLim maxN : ℕ}
    (hp : p.Prime) (hIM : initLim ≤ maxN)
    (hlgLo : (lgLo : ℝ) / Q40R ≤ Real.log (p : ℝ))
    (hlgHi : Real.log (p : ℝ) ≤ (lgHi : ℝ) / Q40R) :
    ∀ (fuel k psiLo psiHi : ℕ) (pp : List PPEntry),
      1 ≤ k →
      maxN < p ^ (k + fuel) →
      (psiLo : ℝ) / Q40R ≤
          ∑ m ∈ (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ k)), Λ m →
      ∑ m ∈ (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ k)), Λ m ≤
          (psiHi : ℝ) / Q40R →
      ppValid initLim maxN (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ k)) pp →
      let res := addPowersAux p lgLo lgHi initLim maxN fuel (p ^ k) psiLo psiHi pp
      (res.psiLo : ℝ) / Q40R ≤ psiWithMinFacLt initLim (p + 1) ∧
      psiWithMinFacLt initLim (p + 1) ≤ (res.psiHi : ℝ) / Q40R ∧
      ppValid initLim maxN (fun m => m.minFac < p + 1) res.pp
  | 0, k, psiLo, psiHi, pp, _, hmaxLt, hLo, hHi, hpp => by
    unfold addPowersAux
    dsimp only
    simp only [Nat.add_zero] at hmaxLt
    have hfilt : (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ k)) =
        (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p + 1) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨hm, h | ⟨h1, _⟩⟩ <;> exact ⟨hm, by omega⟩
      · rintro ⟨hm, h⟩
        refine ⟨hm, ?_⟩
        by_cases hlt : m.minFac < p
        · exact Or.inl hlt
        · exact Or.inr ⟨by omega, lt_of_le_of_lt (hm.2.trans hIM) hmaxLt⟩
    rw [psiWithMinFacLt, ← hfilt]
    refine ⟨hLo, hHi, hpp.1, fun e he => ?_, fun m hm1 hm2 hmpp hmlt => ?_⟩
    · have h := hpp.2.1 e he
      refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
      rcases h.2.2.2.1 with hlt | ⟨heq, _⟩ <;> omega
    · refine hpp.2.2 m hm1 hm2 hmpp ?_
      by_cases hlt : m.minFac < p
      · exact Or.inl hlt
      · exact Or.inr ⟨by omega, lt_of_le_of_lt hm2 hmaxLt⟩
  | fuel + 1, k, psiLo, psiHi, pp, hk1, hmaxLt, hLo, hHi, hpp => by
    unfold addPowersAux
    by_cases hgt : maxN < p ^ k
    · simp only [Nat.blt_eq.mpr hgt, ite_true]
      have hfilt : (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ k)) =
          (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p + 1) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨hm, h | ⟨h1, _⟩⟩ <;> exact ⟨hm, by omega⟩
        · rintro ⟨hm, h⟩
          refine ⟨hm, ?_⟩
          by_cases hlt : m.minFac < p
          · exact Or.inl hlt
          · exact Or.inr ⟨by omega, lt_of_le_of_lt (hm.2.trans hIM) hgt⟩
      rw [psiWithMinFacLt, ← hfilt]
      refine ⟨hLo, hHi, hpp.1, fun e he => ?_, fun m hm1 hm2 hmpp hmlt => ?_⟩
      · have h := hpp.2.1 e he
        refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
        rcases h.2.2.2.1 with hlt | ⟨heq, _⟩ <;> omega
      · refine hpp.2.2 m hm1 hm2 hmpp ?_
        by_cases hlt : m.minFac < p
        · exact Or.inl hlt
        · exact Or.inr ⟨by omega, lt_of_le_of_lt hm2 hgt⟩
    · have hbltF : Nat.blt maxN (p ^ k) = false :=
        Bool.eq_false_iff.mpr fun hc => hgt (Nat.blt_eq.mp hc)
      simp only [hbltF, Bool.false_eq_true, ite_false]
      have hmulPow : Nat.mul (p ^ k) p = p ^ (k + 1) := by rw [nat_mul_eq, pow_succ]
      have hsumStep := sum_filter_add_primePow (initLim := initLim) hp hk1
      have hmaxNext : maxN < p ^ (k + 1 + fuel) := by
        rwa [show k + 1 + fuel = k + (fuel + 1) by omega]
      by_cases hleI : p ^ k ≤ initLim
      · simp only [Nat.ble_eq.mpr hleI, ite_true, hmulPow]
        simp only [hleI, ite_true] at hsumStep
        have hLo' : ((Nat.add psiLo lgLo : ℕ) : ℝ) / Q40R ≤
            ∑ m ∈ (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ (k + 1))), Λ m := by
          rw [nat_add_eq, Nat.cast_add, add_div, hsumStep]; linarith
        have hHi' : ∑ m ∈ (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ (k + 1))), Λ m ≤
            ((Nat.add psiHi lgHi : ℕ) : ℝ) / Q40R := by
          rw [nat_add_eq, Nat.cast_add, add_div, hsumStep]; linarith
        have hpp' : ppValid initLim maxN (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ (k + 1))) pp := by
          refine ⟨hpp.1, fun e he => ?_, fun m hm1 hm2 hmpp hpred => ?_⟩
          · have h := hpp.2.1 e he
            refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
            rcases h.2.2.2.1 with hlt | ⟨heq, hlt⟩
            · exact Or.inl hlt
            · exact Or.inr ⟨heq, lt_trans hlt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k))⟩
          · refine hpp.2.2 m hm1 hm2 hmpp ?_
            rcases hpred with hlt | ⟨hmin, hlt⟩
            · exact Or.inl hlt
            · rcases (primePow_lt_pow_succ_iff hp hk1 hmpp hmin).mp hlt with hlt' | rfl
              · exact Or.inr ⟨hmin, hlt'⟩
              · omega
        exact addPowersAux_spec hp hIM hlgLo hlgHi fuel (k + 1) _ _ pp (by omega) hmaxNext hLo' hHi' hpp'
      · have hbleIF : Nat.ble (p ^ k) initLim = false :=
          Bool.eq_false_iff.mpr fun hc => hleI (Nat.le_of_ble_eq_true hc)
        simp only [hbleIF, Bool.false_eq_true, ite_false, hmulPow]
        simp only [hleI, ite_false, add_zero] at hsumStep
        have hLo' : (psiLo : ℝ) / Q40R ≤
            ∑ m ∈ (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ (k + 1))), Λ m := by
          rw [hsumStep]; exact hLo
        have hHi' : ∑ m ∈ (Finset.Ioc 0 initLim).filter (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ (k + 1))), Λ m ≤
            (psiHi : ℝ) / Q40R := by
          rw [hsumStep]; exact hHi
        have hne : ∀ e ∈ pp, e.pk ≠ p ^ k := by
          intro e he heq
          have h := hpp.2.1 e he
          rw [heq] at h
          dsimp only at h
          rw [primePow_minFac hp hk1] at h
          rcases h.2.2.2.1 with hlt | ⟨_, hlt⟩ <;> omega
        have ⟨hpw', hmem'⟩ := insertPP_spec ⟨p ^ k, lgLo, lgHi⟩ pp hpp.1 hne
        have hpp' : ppValid initLim maxN (fun m => m.minFac < p ∨ (m.minFac = p ∧ m < p ^ (k + 1)))
            (insertPP ⟨p ^ k, lgLo, lgHi⟩ pp) := by
          refine ⟨hpw', fun e he => ?_, fun m hm1 hm2 hmpp hpred => ?_⟩
          · rcases (hmem' e).mp he with rfl | hepp
            · dsimp only
              refine ⟨by omega, by omega, hp.isPrimePow.pow (by omega),
                Or.inr ⟨primePow_minFac hp hk1, Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)⟩, ?_, ?_⟩
              · rw [vonMangoldt_primePow_eq_log hp hk1]; exact hlgLo
              · rw [vonMangoldt_primePow_eq_log hp hk1]; exact hlgHi
            · have h := hpp.2.1 e hepp
              refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
              rcases h.2.2.2.1 with hlt | ⟨heq, hlt⟩
              · exact Or.inl hlt
              · exact Or.inr ⟨heq, lt_trans hlt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k))⟩
          · rcases hpred with hlt | ⟨hmin, hlt⟩
            · obtain ⟨e, he, rfl⟩ := hpp.2.2 m hm1 hm2 hmpp (Or.inl hlt)
              exact ⟨e, (hmem' e).mpr (Or.inr he), rfl⟩
            · rcases (primePow_lt_pow_succ_iff hp hk1 hmpp hmin).mp hlt with hlt' | rfl
              · obtain ⟨e, he, rfl⟩ := hpp.2.2 m hm1 hm2 hmpp (Or.inr ⟨hmin, hlt'⟩)
                exact ⟨e, (hmem' e).mpr (Or.inr he), rfl⟩
              · exact ⟨⟨p ^ k, lgLo, lgHi⟩, (hmem' _).mpr (Or.inl rfl), rfl⟩
        exact addPowersAux_spec hp hIM hlgLo hlgHi fuel (k + 1) psiLo psiHi _ (by omega) hmaxNext hLo' hHi' hpp'

private theorem initSmallAux_spec {compMask maxN powFuel : ℕ}
    (hMask4096 : ∀ m, 3 ≤ m → m ≤ 4095 → m % 2 = 1 → (compMask.testBit (m / 2) = false ↔ m.Prime))
    (hIM : INIT_LIM ≤ maxN) (hMaxLe : maxN ≤ INIT_LIM * INIT_LIM)
    (hFuel : maxN < 2 ^ (1 + powFuel)) :
    ∀ (rem n prevLo prevHi psiLo psiHi : ℕ) (ops : List ℕ) (pp : List PPEntry),
      2 ≤ n →
      n + rem = INIT_LIM + 1 →
      (32 < n → (prevLo : ℝ) / Q40R ≤ Real.log ((n - 1 : ℕ) : ℝ) ∧
                 Real.log ((n - 1 : ℕ) : ℝ) ≤ (prevHi : ℝ) / Q40R) →
      (psiLo : ℝ) / Q40R ≤ psiWithMinFacLt INIT_LIM n →
      psiWithMinFacLt INIT_LIM n ≤ (psiHi : ℝ) / Q40R →
      (∀ d ∈ ops, 3 ≤ d ∧ d % 2 = 1 ∧ d.Prime) →
      (∀ p, 3 ≤ p → p < n → p % 2 = 1 → p.Prime → p * p ≤ maxN → p ∈ ops) →
      ppValid INIT_LIM maxN (fun m => m.minFac < n) pp →
      let st := initSmallAux compMask INIT_LIM maxN powFuel rem n prevLo prevHi psiLo psiHi ops pp
      (st.psiLo : ℝ) / Q40R ≤ Chebyshev.psi (INIT_LIM : ℝ) ∧
      Chebyshev.psi (INIT_LIM : ℝ) ≤ (st.psiHi : ℝ) / Q40R ∧
      (st.lgLo : ℝ) / Q40R ≤ Real.log (INIT_LIM : ℝ) ∧
      Real.log (INIT_LIM : ℝ) ≤ (st.lgHi : ℝ) / Q40R ∧
      (∀ d ∈ st.oddPrimes, 3 ≤ d ∧ d % 2 = 1 ∧ d.Prime) ∧
      (∀ p, 3 ≤ p → p % 2 = 1 → p.Prime → p * p ≤ maxN → p ∈ st.oddPrimes) ∧
      st.pp.Pairwise (fun a b => a.pk < b.pk) ∧
      (∀ e ∈ st.pp, INIT_LIM < e.pk ∧ e.pk ≤ maxN ∧ isHigherPP e.pk ∧
        (e.lgLo : ℝ) / Q40R ≤ Λ e.pk ∧ Λ e.pk ≤ (e.lgHi : ℝ) / Q40R) ∧
      (∀ m, INIT_LIM < m → m ≤ maxN → isHigherPP m → ∃ e ∈ st.pp, e.pk = m)
  | 0, n, prevLo, prevHi, psiLo, psiHi, ops, pp, hn2, hsum, hprev, hpsiLo, hpsiHi, hops1, hops2, hpp => by
    unfold initSmallAux
    dsimp only
    have hnEq : n = INIT_LIM + 1 := by omega
    subst hnEq
    have hlog := hprev (by unfold INIT_LIM; omega)
    have hsub1 : INIT_LIM + 1 - 1 = INIT_LIM := by omega
    rw [hsub1] at hlog
    have hpsiEq : psiWithMinFacLt INIT_LIM (INIT_LIM + 1) = Chebyshev.psi (INIT_LIM : ℝ) := by
      unfold psiWithMinFacLt Chebyshev.psi
      rw [Nat.floor_natCast]
      have hfilt : (Finset.Ioc 0 INIT_LIM).filter (fun m => m.minFac < INIT_LIM + 1) = Finset.Ioc 0 INIT_LIM := by
        rw [Finset.filter_eq_self]
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Ioc.mp hm).1
        have hmLe : m ≤ INIT_LIM := (Finset.mem_Ioc.mp hm).2
        have : m.minFac ≤ m := Nat.minFac_le hm1
        omega
      rw [hfilt]
    rw [hpsiEq] at hpsiLo hpsiHi
    refine ⟨hpsiLo, hpsiHi, hlog.1, hlog.2, hops1, fun p hp3 hpOdd hpP hpSq => ?_,
      hpp.1, fun e he => ?_, fun m hm1 hm2 hmh => ?_⟩
    · have hpLe : p ≤ INIT_LIM := by nlinarith
      exact hops2 p hp3 (by omega) hpOdd hpP hpSq
    · have h := hpp.2.1 e he
      have hnp : ¬ e.pk.Prime := by
        intro hpr
        have hmin := hpr.minFac_eq
        omega
      exact ⟨h.1, h.2.1, isHigherPP_iff_primePow_not_prime.mpr ⟨h.2.2.1, hnp⟩, h.2.2.2.2⟩
    · rcases hmh with ⟨p, k, hp, hk2, rfl⟩
      have hpSq : p * p ≤ p ^ k := by
        calc p * p = p ^ 2 := by ring
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      have hpLe : p ≤ INIT_LIM := by nlinarith
      exact hpp.2.2 (p ^ k) hm1 hm2 (hp.isPrimePow.pow (by omega))
        (by dsimp only; rw [primePow_minFac hp (by omega)]; omega)
  | rem + 1, n, prevLo, prevHi, psiLo, psiHi, ops, pp, hn2, hsum, hprev, hpsiLo, hpsiHi, hops1, hops2, hpp => by
    have hlogN := nextLog40_sound hn2 hprev
    rw [initSmallAux]
    cases hlgEq : nextLog40 n prevLo prevHi with
    | mk lgLo lgHi =>
      rw [hlgEq] at hlogN
      have hlgLo : (lgLo : ℝ) / Q40R ≤ Real.log (n : ℝ) := hlogN.1
      have hlgHi : Real.log (n : ℝ) ≤ (lgHi : ℝ) / Q40R := hlogN.2
      have hlgLe : lgLo ≤ lgHi := by
        have : (lgLo : ℝ) / Q40R ≤ (lgHi : ℝ) / Q40R := hlgLo.trans hlgHi
        have hR : (lgLo : ℝ) ≤ (lgHi : ℝ) := by
          have := mul_le_mul_of_nonneg_right this Q40R_pos.le
          rwa [div_mul_cancel₀ _ Q40R_pos.ne', div_mul_cancel₀ _ Q40R_pos.ne'] at this
        exact_mod_cast hR
      have hbleT : Nat.ble lgLo lgHi = true := Nat.ble_eq.mpr hlgLe
      dsimp only
      simp only [hbleT, Bool.not_true, Bool.false_eq_true, ite_false]
      have hisP : (if Nat.beq n 2 then true
          else if Nat.beq (Nat.land n 1) 0 then false
          else Nat.beq (Nat.land (Nat.shiftRight compMask (Nat.shiftRight n 1)) 1) 0) =
          decide n.Prime := by
        by_cases hn2eq : n = 2
        · subst hn2eq
          have h2p : Nat.Prime 2 := Nat.prime_two
          simp [Nat.beq, h2p]
        · have hbeq2 : Nat.beq n 2 = false :=
            Bool.eq_false_iff.mpr fun h => hn2eq (Nat.eq_of_beq_eq_true h)
          simp only [hbeq2, Bool.false_eq_true, ite_false]
          rw [nat_land_one]
          by_cases heven : n % 2 = 0
          · simp only [Nat.beq_eq.mpr heven, ite_true]
            have hnp : ¬ n.Prime := fun hp => by
              have h2d : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
              rcases hp.eq_one_or_self_of_dvd 2 h2d with h1 | h2 <;> omega
            simp [hnp]
          · have hbeqE : Nat.beq (n % 2) 0 = false :=
              Bool.eq_false_iff.mpr fun h => heven (Nat.eq_of_beq_eq_true h)
            simp only [hbeqE, Bool.false_eq_true, ite_false]
            have hnOdd : n % 2 = 1 := by omega
            have hn3 : 3 ≤ n := by omega
            have hn4095 : n ≤ 4095 := by unfold INIT_LIM at hsum; omega
            have hbit : Nat.land (Nat.shiftRight compMask (Nat.shiftRight n 1)) 1 =
                if compMask.testBit (n / 2) then 1 else 0 := by
              rw [nat_land_one, nat_shiftRight_div, nat_shiftRight_div]
              have : (2 ^ 1 : ℕ) = 2 := by norm_num
              rw [this, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
              rcases Nat.mod_two_eq_zero_or_one (compMask / 2 ^ (n / 2)) with h | h <;> simp [h]
            rw [hbit]
            by_cases hp : n.Prime
            · have htb := (hMask4096 n hn3 hn4095 hnOdd).mpr hp
              simp [htb, hp]
            · have htb : compMask.testBit (n / 2) = true := by
                by_contra h
                exact hp ((hMask4096 n hn3 hn4095 hnOdd).mp (Bool.eq_false_iff.mpr h))
              simp [htb, hp, Nat.beq]
      rw [hisP]
      have hprevNext : 32 < n + 1 →
          (lgLo : ℝ) / Q40R ≤ Real.log ((n + 1 - 1 : ℕ) : ℝ) ∧
          Real.log ((n + 1 - 1 : ℕ) : ℝ) ≤ (lgHi : ℝ) / Q40R := by
        intro _; exact ⟨by simpa using hlgLo, by simpa using hlgHi⟩
      by_cases hp : n.Prime
      · simp only [decide_eq_true hp, ite_true]
        have hmaxPow : maxN < n ^ (1 + powFuel) :=
          lt_of_lt_of_le hFuel (Nat.pow_le_pow_left hp.two_le (1 + powFuel))
        have hfilt0 : (Finset.Ioc 0 INIT_LIM).filter (fun m => m.minFac < n ∨ (m.minFac = n ∧ m < n ^ 1)) =
            (Finset.Ioc 0 INIT_LIM).filter (fun m => m.minFac < n) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Ioc, pow_one]
          constructor
          · rintro ⟨hm, hlt | ⟨heq, hlt⟩⟩
            · exact ⟨hm, hlt⟩
            · have : m.minFac ≤ m := Nat.minFac_le hm.1
              omega
          · rintro ⟨hm, hlt⟩; exact ⟨hm, Or.inl hlt⟩
        have hpp0 : ppValid INIT_LIM maxN (fun m => m.minFac < n ∨ (m.minFac = n ∧ m < n ^ 1)) pp := by
          refine ⟨hpp.1, fun e he => ?_, fun m hm1 hm2 hmpp hpred => ?_⟩
          · have h := hpp.2.1 e he
            exact ⟨h.1, h.2.1, h.2.2.1, Or.inl h.2.2.2.1, h.2.2.2.2⟩
          · refine hpp.2.2 m hm1 hm2 hmpp ?_
            rcases hpred with hlt | ⟨heq, hlt⟩
            · exact hlt
            · have : m.minFac ≤ m := Nat.minFac_le (by omega)
              rw [pow_one] at hlt; omega
        have hLo0 : (psiLo : ℝ) / Q40R ≤
            ∑ m ∈ (Finset.Ioc 0 INIT_LIM).filter (fun m => m.minFac < n ∨ (m.minFac = n ∧ m < n ^ 1)), Λ m := by
          rw [hfilt0]; exact hpsiLo
        have hHi0 : ∑ m ∈ (Finset.Ioc 0 INIT_LIM).filter (fun m => m.minFac < n ∨ (m.minFac = n ∧ m < n ^ 1)), Λ m ≤
            (psiHi : ℝ) / Q40R := by
          rw [hfilt0]; exact hpsiHi
        have hpow := addPowersAux_spec hp hIM hlgLo hlgHi powFuel 1 psiLo psiHi pp (by omega) hmaxPow hLo0 hHi0 hpp0
        rw [pow_one] at hpow
        cases hpowEq : addPowersAux n lgLo lgHi INIT_LIM maxN powFuel n psiLo psiHi pp with
        | mk psiLo' psiHi' pp' =>
          rw [hpowEq] at hpow
          dsimp only at hpow ⊢
          rw [nat_add_eq]
          refine initSmallAux_spec hMask4096 hIM hMaxLe hFuel rem (n + 1) lgLo lgHi psiLo' psiHi' _ pp'
            (by omega) (by omega) hprevNext hpow.1 hpow.2.1 ?_ ?_ hpow.2.2
          · intro d hd
            by_cases hc : 3 ≤ n ∧ n * n ≤ maxN
            · have hbt : (Nat.ble 3 n && Nat.ble (Nat.mul n n) maxN) = true := by
                rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, nat_mul_eq]; exact hc
              simp only [hbt, ite_true, List.mem_cons] at hd
              rcases hd with hdn | hd'
              · subst hdn
                refine ⟨hc.1, ?_, hp⟩
                by_contra h
                have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
                rcases hp.eq_one_or_self_of_dvd 2 h2d with h1 | h2 <;> omega
              · exact hops1 d hd'
            · have hbf : (Nat.ble 3 n && Nat.ble (Nat.mul n n) maxN) = false := by
                rw [Bool.and_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff,
                  ne_eq, ne_eq, Nat.ble_eq, Nat.ble_eq, nat_mul_eq]
                tauto
              simp only [hbf, Bool.false_eq_true, ite_false] at hd
              exact hops1 d hd
          · intro p hp3 hpLt hpOdd hpP hpSq
            by_cases hpeq : p = n
            · subst hpeq
              have hbt : (Nat.ble 3 p && Nat.ble (Nat.mul p p) maxN) = true := by
                rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, nat_mul_eq]; exact ⟨hp3, hpSq⟩
              simp only [hbt, ite_true, List.mem_cons, true_or]
            · have hmem := hops2 p hp3 (by omega) hpOdd hpP hpSq
              split_ifs
              · exact List.mem_cons_of_mem _ hmem
              · exact hmem
      · simp only [decide_eq_false hp, Bool.false_eq_true, ite_false]
        have hnoMin : ∀ m : ℕ, 1 ≤ m → m.minFac ≠ n := by
          intro m hm1 heq
          by_cases hmEq1 : m = 1
          · subst hmEq1; simp at heq; omega
          · exact hp (heq ▸ Nat.minFac_prime hmEq1)
        have hpsiSame : psiWithMinFacLt INIT_LIM (n + 1) = psiWithMinFacLt INIT_LIM n := by
          unfold psiWithMinFacLt
          congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_Ioc]
          constructor
          · rintro ⟨hm, hlt⟩; have := hnoMin m hm.1; exact ⟨hm, by omega⟩
          · rintro ⟨hm, hlt⟩; exact ⟨hm, by omega⟩
        have hppSame : ppValid INIT_LIM maxN (fun m => m.minFac < n + 1) pp := by
          refine ⟨hpp.1, fun e he => ?_, fun m hm1 hm2 hmpp hlt => ?_⟩
          · have h := hpp.2.1 e he
            exact ⟨h.1, h.2.1, h.2.2.1, by omega, h.2.2.2.2⟩
          · have := hnoMin m (by omega)
            exact hpp.2.2 m hm1 hm2 hmpp (by omega)
        rw [nat_add_eq]
        refine initSmallAux_spec hMask4096 hIM hMaxLe hFuel rem (n + 1) lgLo lgHi psiLo psiHi ops pp
          (by omega) (by omega) hprevNext (hpsiSame ▸ hpsiLo) (hpsiSame ▸ hpsiHi) hops1 ?_ hppSame
        intro p hp3 hpLt hpOdd hpP hpSq
        have hne : p ≠ n := fun heq => hp (heq ▸ hpP)
        exact hops2 p hp3 (by omega) hpOdd hpP hpSq

private theorem initSmall4096_sound {maxN : ℕ}
    (hIM : INIT_LIM ≤ maxN) (hMaxLe : maxN ≤ INIT_LIM * INIT_LIM) :
    let st := initSmall4096 maxN
    (st.psiLo : ℝ) / Q40R ≤ Chebyshev.psi (INIT_LIM : ℝ) ∧
    Chebyshev.psi (INIT_LIM : ℝ) ≤ (st.psiHi : ℝ) / Q40R ∧
    (st.lgLo : ℝ) / Q40R ≤ Real.log (INIT_LIM : ℝ) ∧
    Real.log (INIT_LIM : ℝ) ≤ (st.lgHi : ℝ) / Q40R ∧
    (∀ d ∈ st.oddPrimes, 3 ≤ d ∧ d % 2 = 1 ∧ d.Prime) ∧
    (∀ p, 3 ≤ p → p % 2 = 1 → p.Prime → p * p ≤ maxN → p ∈ st.oddPrimes) ∧
    st.pp.Pairwise (fun a b => a.pk < b.pk) ∧
    (∀ e ∈ st.pp, INIT_LIM < e.pk ∧ e.pk ≤ maxN ∧ isHigherPP e.pk ∧
      (e.lgLo : ℝ) / Q40R ≤ Λ e.pk ∧ Λ e.pk ≤ (e.lgHi : ℝ) / Q40R) ∧
    (∀ m, INIT_LIM < m → m ≤ maxN → isHigherPP m → ∃ e ∈ st.pp, e.pk = m) := by
  unfold initSmall4096
  have hpsi2 : psiWithMinFacLt INIT_LIM 2 = 0 := by
    unfold psiWithMinFacLt
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    have hm1 : m = 1 := by
      by_contra hne
      have := (Nat.minFac_prime hne).two_le
      omega
    subst hm1; simp
  have hFuel25 : maxN < 2 ^ (1 + 25) := by
    have hlim : INIT_LIM * INIT_LIM < 2 ^ (1 + 25) := by unfold INIT_LIM; norm_num
    omega
  refine initSmallAux_spec (fun _ h3 hle hodd => smallCompMask4096_prime h3 hle hodd)
    hIM hMaxLe hFuel25 (Nat.sub INIT_LIM 1) 2 0 0 0 0 [] []
    (by omega) (by unfold INIT_LIM; norm_num) (by omega)
    (by rw [hpsi2]; simp) (by rw [hpsi2]; simp)
    (by simp) (by intro p _ hlt; omega) ?_
  refine ⟨List.Pairwise.nil, by simp, fun m hm1 _ _ hlt => ?_⟩
  have := (Nat.minFac_prime (by unfold INIT_LIM at hm1; omega : m ≠ 1)).two_le
  omega

/-! ### 5. Monotone Block-Sandwich & Bitmask Sieve Soundness -/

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

private theorem psiBoundOn_of_block_bounds {B B' : ℕ} (hB : 1 ≤ B) (_hord : B ≤ B')
    (hUp : Chebyshev.psi (B' : ℝ) ≤ (B : ℝ) + (47 / 50 : ℝ) * Real.sqrt (B : ℝ))
    (hDn : (B' : ℝ) - (47 / 50 : ℝ) * Real.sqrt (B' : ℝ) ≤ Chebyshev.psi (B : ℝ)) :
    Buthe.PsiBoundOn B B' := by
  intro x hxLo hxHi
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hpsiUp : Chebyshev.psi x ≤ Chebyshev.psi (B' : ℝ) := Chebyshev.psi_mono hxHi
  have hpsiDn : Chebyshev.psi (B : ℝ) ≤ Chebyshev.psi x := Chebyshev.psi_mono hxLo.le
  have hsqUp : Real.sqrt (B : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hxLo.le
  have hsubDn : x - (47 / 50 : ℝ) * Real.sqrt x ≤ (B' : ℝ) - (47 / 50 : ℝ) * Real.sqrt (B' : ℝ) :=
    sub_094_sqrt_mono' hx1 hxHi
  rw [abs_sub_le_iff]
  constructor <;> linarith

private theorem sq_check_up_sound {psiHi' B : ℕ}
    (hok : Nat.ble (Nat.mul 2500 (Nat.mul (Nat.sub psiHi' (Nat.shiftLeft B 40))
                                          (Nat.sub psiHi' (Nat.shiftLeft B 40))))
                   (Nat.mul 2209 (Nat.shiftLeft B 80)) = true) :
    (psiHi' : ℝ) / Q40R ≤ (B : ℝ) + (47 / 50 : ℝ) * Real.sqrt (B : ℝ) := by
  have hq : ((2 ^ 40 : ℕ) : ℝ) = Q40R := by unfold Q40R Q40N; norm_num
  by_cases hle : psiHi' ≤ Nat.shiftLeft B 40
  · have hR : (psiHi' : ℝ) ≤ (B : ℝ) * Q40R := by
      rw [nat_shiftLeft_mul] at hle
      have hcast : (psiHi' : ℝ) ≤ ((B * 2 ^ 40 : ℕ) : ℝ) := by exact_mod_cast hle
      rw [Nat.cast_mul, hq] at hcast
      exact hcast
    have hdiv : (psiHi' : ℝ) / Q40R ≤ (B : ℝ) := (div_le_iff₀ Q40R_pos).mpr hR
    linarith [Real.sqrt_nonneg (B : ℝ)]
  · have hnat := Nat.le_of_ble_eq_true hok
    simp only [nat_mul_eq, nat_sub_eq, nat_shiftLeft_mul] at hnat
    set d := psiHi' - B * 2 ^ 40
    have hdR : (d : ℝ) / Q40R = (psiHi' : ℝ) / Q40R - (B : ℝ) := by
      have hge : B * 2 ^ 40 ≤ psiHi' := by rw [nat_shiftLeft_mul] at hle; omega
      dsimp only [d]; rw [Nat.cast_sub hge, sub_div, Nat.cast_mul, hq, mul_div_cancel_right₀ _ Q40R_pos.ne']
    have hsqR : (50 * ((d : ℝ) / Q40R)) ^ 2 ≤ (47 * Real.sqrt (B : ℝ)) ^ 2 := by
      have hcast : ((2500 * (d * d) : ℕ) : ℝ) ≤ ((2209 * (B * 2 ^ 80) : ℕ) : ℝ) := by exact_mod_cast hnat
      have hdiv := div_le_div_of_nonneg_right hcast (sq_pos_of_pos Q40R_pos).le
      have h80 : ((2 ^ 80 : ℕ) : ℝ) = Q40R ^ 2 := by rw [Q40R_eq]; norm_num
      have hsqB : Real.sqrt (B : ℝ) ^ 2 = (B : ℝ) := Real.sq_sqrt (Nat.cast_nonneg B)
      calc (50 * ((d : ℝ) / Q40R)) ^ 2
          = ((2500 * (d * d) : ℕ) : ℝ) / Q40R ^ 2 := by push_cast; ring
        _ ≤ ((2209 * (B * 2 ^ 80) : ℕ) : ℝ) / Q40R ^ 2 := hdiv
        _ = 2209 * (B : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_mul, h80]; field_simp [Q40R_pos.ne']; ring
        _ = (47 * Real.sqrt (B : ℝ)) ^ 2 := by rw [mul_pow, hsqB]; norm_num
    have hnn1 : 0 ≤ 50 * ((d : ℝ) / Q40R) := by positivity
    have hnn2 : 0 ≤ 47 * Real.sqrt (B : ℝ) := by positivity
    have hlin : 50 * ((d : ℝ) / Q40R) ≤ 47 * Real.sqrt (B : ℝ) := by nlinarith only [hsqR, hnn1, hnn2]
    rw [hdR] at hlin; linarith

private theorem sq_check_dn_sound {psiLo B' : ℕ}
    (hok : Nat.ble (Nat.mul 2500 (Nat.mul (Nat.sub (Nat.shiftLeft B' 40) psiLo)
                                          (Nat.sub (Nat.shiftLeft B' 40) psiLo)))
                   (Nat.mul 2209 (Nat.shiftLeft B' 80)) = true) :
    (B' : ℝ) - (47 / 50 : ℝ) * Real.sqrt (B' : ℝ) ≤ (psiLo : ℝ) / Q40R := by
  have hq : ((2 ^ 40 : ℕ) : ℝ) = Q40R := by unfold Q40R Q40N; norm_num
  by_cases hle : Nat.shiftLeft B' 40 ≤ psiLo
  · have hR : (B' : ℝ) * Q40R ≤ (psiLo : ℝ) := by
      rw [nat_shiftLeft_mul] at hle
      have hcast : ((B' * 2 ^ 40 : ℕ) : ℝ) ≤ (psiLo : ℝ) := by exact_mod_cast hle
      rw [Nat.cast_mul, hq] at hcast
      exact hcast
    have hdiv : (B' : ℝ) ≤ (psiLo : ℝ) / Q40R := (le_div_iff₀ Q40R_pos).mpr hR
    linarith [Real.sqrt_nonneg (B' : ℝ)]
  · have hnat := Nat.le_of_ble_eq_true hok
    simp only [nat_mul_eq, nat_sub_eq, nat_shiftLeft_mul] at hnat
    set d := B' * 2 ^ 40 - psiLo
    have hdR : (d : ℝ) / Q40R = (B' : ℝ) - (psiLo : ℝ) / Q40R := by
      have hge : psiLo ≤ B' * 2 ^ 40 := by rw [nat_shiftLeft_mul] at hle; omega
      dsimp only [d]; rw [Nat.cast_sub hge, sub_div, Nat.cast_mul, hq, mul_div_cancel_right₀ _ Q40R_pos.ne']
    have hsqR : (50 * ((d : ℝ) / Q40R)) ^ 2 ≤ (47 * Real.sqrt (B' : ℝ)) ^ 2 := by
      have hcast : ((2500 * (d * d) : ℕ) : ℝ) ≤ ((2209 * (B' * 2 ^ 80) : ℕ) : ℝ) := by exact_mod_cast hnat
      have hdiv := div_le_div_of_nonneg_right hcast (sq_pos_of_pos Q40R_pos).le
      have h80 : ((2 ^ 80 : ℕ) : ℝ) = Q40R ^ 2 := by rw [Q40R_eq]; norm_num
      have hsqB : Real.sqrt (B' : ℝ) ^ 2 = (B' : ℝ) := Real.sq_sqrt (Nat.cast_nonneg B')
      calc (50 * ((d : ℝ) / Q40R)) ^ 2
          = ((2500 * (d * d) : ℕ) : ℝ) / Q40R ^ 2 := by push_cast; ring
        _ ≤ ((2209 * (B' * 2 ^ 80) : ℕ) : ℝ) / Q40R ^ 2 := hdiv
        _ = 2209 * (B' : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_mul, h80]; field_simp [Q40R_pos.ne']; ring
        _ = (47 * Real.sqrt (B' : ℝ)) ^ 2 := by rw [mul_pow, hsqB]; norm_num
    have hnn1 : 0 ≤ 50 * ((d : ℝ) / Q40R) := by positivity
    have hnn2 : 0 ≤ 47 * Real.sqrt (B' : ℝ) := by positivity
    have hlin : 50 * ((d : ℝ) / Q40R) ≤ 47 * Real.sqrt (B' : ℝ) := by nlinarith only [hsqR, hnn1, hnn2]
    rw [hdR] at hlin; linarith

private theorem popPPUpTo_spec {hi : ℕ} :
    ∀ (pp : List PPEntry) (lo hiAcc : ℕ),
      pp.Pairwise (fun a b => a.pk < b.pk) →
      (∀ e ∈ pp, (e.lgLo : ℝ) / Q40R ≤ Λ e.pk ∧ Λ e.pk ≤ (e.lgHi : ℝ) / Q40R) →
      let res := popPPUpTo hi pp lo hiAcc
      res.pp.Pairwise (fun a b => a.pk < b.pk) ∧
      (∀ e ∈ res.pp, hi < e.pk) ∧
      (∀ e, e ∈ pp ↔ (e ∈ pp ∧ e.pk ≤ hi) ∨ e ∈ res.pp) ∧
      (∀ e ∈ res.pp, e ∈ pp) ∧
      (res.psiLo : ℝ) / Q40R ≤ (lo : ℝ) / Q40R + ((pp.filter (fun e => decide (e.pk ≤ hi))).map (fun e => Λ e.pk)).sum ∧
      (hiAcc : ℝ) / Q40R + ((pp.filter (fun e => decide (e.pk ≤ hi))).map (fun e => Λ e.pk)).sum ≤ (res.psiHi : ℝ) / Q40R
  | [], lo, hiAcc, _, _ => by
    simp [popPPUpTo]
  | e :: rest, lo, hiAcc, hpw, hbnd => by
    unfold popPPUpTo
    rw [List.pairwise_cons] at hpw
    have heBnd := hbnd e (.head _)
    by_cases hle : e.pk ≤ hi
    · simp only [Nat.ble_eq.mpr hle, ite_true]
      have hih := popPPUpTo_spec (hi := hi) rest (Nat.add lo e.lgLo) (Nat.add hiAcc e.lgHi)
        hpw.2 (fun x hx => hbnd x (.tail _ hx))
      have hfilt : ((e :: rest).filter (fun x => decide (x.pk ≤ hi))).map (fun x => Λ x.pk) =
          Λ e.pk :: (rest.filter (fun x => decide (x.pk ≤ hi))).map (fun x => Λ x.pk) := by
        simp [hle]
      rw [hfilt, List.sum_cons]
      refine ⟨hih.1, hih.2.1, fun x => ?_, fun x hx => List.mem_cons_of_mem _ (hih.2.2.2.1 x hx), ?_, ?_⟩
      · simp only [List.mem_cons]
        constructor
        · rintro (rfl | hx)
          · exact Or.inl ⟨Or.inl rfl, hle⟩
          · rcases (hih.2.2.1 x).mp hx with ⟨hxr, hxle⟩ | hxres
            · exact Or.inl ⟨Or.inr hxr, hxle⟩
            · exact Or.inr hxres
        · rintro (⟨hxr, _⟩ | hxres)
          · exact hxr
          · exact Or.inr (hih.2.2.2.1 x hxres)
      · have h1 := hih.2.2.2.2.1
        have hadd : ((Nat.add lo e.lgLo : ℕ) : ℝ) / Q40R = (lo : ℝ) / Q40R + (e.lgLo : ℝ) / Q40R := by
          rw [nat_add_eq, Nat.cast_add, add_div]
        linarith only [h1, hadd, heBnd.1]
      · have h2 := hih.2.2.2.2.2
        have hadd : ((Nat.add hiAcc e.lgHi : ℕ) : ℝ) / Q40R = (hiAcc : ℝ) / Q40R + (e.lgHi : ℝ) / Q40R := by
          rw [nat_add_eq, Nat.cast_add, add_div]
        linarith only [h2, hadd, heBnd.2]
    · have hf : Nat.ble e.pk hi = false :=
        Bool.eq_false_iff.mpr fun hc => hle (Nat.le_of_ble_eq_true hc)
      simp only [hf, Bool.false_eq_true, ite_false]
      have hfiltEmpty : (e :: rest).filter (fun x => decide (x.pk ≤ hi)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq, not_le]
        rcases List.mem_cons.mp hx with rfl | hxr
        · omega
        · have := hpw.1 x hxr; omega
      rw [hfiltEmpty, List.map_nil, List.sum_nil, add_zero, add_zero]
      refine ⟨List.pairwise_cons.mpr hpw, fun x hx => ?_, fun x => by tauto, fun _ h => h, le_rfl, le_rfl⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · omega
      · have := hpw.1 x hxr; omega

open Classical in
private theorem list_sum_eq_finset_sum_higherPP {B B' : ℕ} {pp : List PPEntry}
    (hpw : pp.Pairwise (fun a b => a.pk < b.pk))
    (hmem1 : ∀ e ∈ pp, B < e.pk ∧ isHigherPP e.pk)
    (hmem2 : ∀ m, B < m → m ≤ B' → isHigherPP m → ∃ e ∈ pp, e.pk = m) :
    ((pp.filter (fun e => decide (e.pk ≤ B'))).map (fun e => Λ e.pk)).sum =
      ∑ m ∈ (Finset.Ioc B B').filter isHigherPP, Λ m := by
  set l := pp.filter (fun e => decide (e.pk ≤ B'))
  have hpwL : l.Pairwise (fun a b => a.pk < b.pk) := hpw.filter _
  have hnodup : (l.map PPEntry.pk).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact hpwL.imp fun h => ne_of_lt h
  have hmapEq : (l.map (fun e => Λ e.pk)).sum = ((l.map PPEntry.pk).map (fun m => Λ m)).sum := by
    rw [List.map_map]; rfl
  rw [hmapEq, ← List.sum_toFinset _ hnodup]
  congr 1
  ext m
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Finset.mem_filter, Finset.mem_Ioc, l]
  constructor
  · rintro ⟨e, ⟨hepp, hele⟩, rfl⟩
    have h := hmem1 e hepp
    exact ⟨⟨h.1, hele⟩, h.2⟩
  · rintro ⟨⟨hBm, hmB'⟩, hmh⟩
    obtain ⟨e, hepp, rfl⟩ := hmem2 m hBm hmB' hmh
    exact ⟨e, ⟨hepp, hmB'⟩, rfl⟩

private def WalkInv (maxN checkFrom B : ℕ) (st : WalkState) : Prop :=
  st.ok = true →
    let effB := max INIT_LIM B
    (st.psiLo : ℝ) / Q40R ≤ Chebyshev.psi (effB : ℝ) ∧
    Chebyshev.psi (effB : ℝ) ≤ (st.psiHi : ℝ) / Q40R ∧
    (st.lgLo : ℝ) / Q40R ≤ Real.log (effB : ℝ) ∧
    Real.log (effB : ℝ) ≤ (st.lgHi : ℝ) / Q40R ∧
    st.pp.Pairwise (fun a b => a.pk < b.pk) ∧
    (∀ e ∈ st.pp, effB < e.pk ∧ e.pk ≤ maxN ∧ isHigherPP e.pk ∧
      (e.lgLo : ℝ) / Q40R ≤ Λ e.pk ∧ Λ e.pk ≤ (e.lgHi : ℝ) / Q40R) ∧
    (∀ m, effB < m → m ≤ maxN → isHigherPP m → ∃ e ∈ st.pp, e.pk = m) ∧
    (checkFrom ≤ effB → Buthe.PsiBoundOn checkFrom effB)

private theorem psi_Ioc_split {B B' : ℕ} (hBB' : B ≤ B') :
    Chebyshev.psi (B' : ℝ) = Chebyshev.psi (B : ℝ) + ∑ m ∈ Finset.Ioc B B', Λ m := by
  unfold Chebyshev.psi
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hsub : Finset.Ioc 0 B ⊆ Finset.Ioc 0 B' := Finset.Ioc_subset_Ioc_right hBB'
  rw [← Finset.sum_sdiff hsub, add_comm]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext m
  simp only [Finset.mem_sdiff, Finset.mem_Ioc]
  omega

private theorem testBit_two_pow_sub_one_sub :
    ∀ (k x j : ℕ), x < 2 ^ k → j < k → ((2 ^ k - 1) - x).testBit j = !x.testBit j
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, x, j, hx, hj => by
    have hdivLt : x / 2 < 2 ^ k := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hx)
    have hpow : 2 ^ (k + 1) - 1 = 1 + 2 * (2 ^ k - 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ']; omega
    have hsplit : (2 ^ (k + 1) - 1) - x = (1 - x % 2) + 2 * ((2 ^ k - 1) - x / 2) := by
      have hx2 := Nat.div_add_mod x 2
      have hxm : x % 2 < 2 := Nat.mod_lt x (by omega)
      omega
    have h1lt : 1 - x % 2 < 2 ^ 1 := by omega
    have h21 : 2 * ((2 ^ k - 1) - x / 2) = 2 ^ 1 * ((2 ^ k - 1) - x / 2) := by ring
    rw [hsplit, h21, testBit_add_mul_pow2 h1lt]
    cases j with
    | zero =>
      simp only [Nat.zero_lt_one, ite_true, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    | succ j' =>
      have hnot : ¬ (j' + 1 < 1) := by omega
      simp only [hnot, ite_false, Nat.add_sub_cancel]
      rw [testBit_two_pow_sub_one_sub k (x / 2) j' hdivLt (by omega), Nat.testBit_succ]

open Classical in
private theorem stepLeaf_sound {maxN checkFrom leafExp B compBits : ℕ} {st : WalkState}
    (hBEven : B % 2 = 0)
    (hAlignInit : B < INIT_LIM → B + 2 ^ (leafExp + 1) ≤ INIT_LIM)
    (hAlignCheck : B < checkFrom → B + 2 ^ (leafExp + 1) ≤ checkFrom)
    (_hCheckGe : INIT_LIM ≤ checkFrom)
    (hB'Le : B + 2 ^ (leafExp + 1) ≤ maxN)
    (hMask : ∀ j < 2 ^ leafExp, INIT_LIM ≤ B →
      (compBits.testBit j = false ↔ Nat.Prime (B + 2 * j + 1)))
    (hInv : WalkInv maxN checkFrom B st) :
    WalkInv maxN checkFrom (B + 2 ^ (leafExp + 1)) (stepLeaf INIT_LIM checkFrom leafExp B compBits st) := by
  cases st with
  | mk psiLo psiHi lgLo lgHi pp ok =>
    unfold stepLeaf
    cases ok with
    | false =>
      intro h; simp at h
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      by_cases hBlt : B < INIT_LIM
      · simp only [Nat.blt_eq.mpr hBlt, ite_true]
        intro _
        have h1 : max INIT_LIM B = INIT_LIM := max_eq_left hBlt.le
        have h2 : max INIT_LIM (B + 2 ^ (leafExp + 1)) = INIT_LIM := max_eq_left (hAlignInit hBlt)
        have hi := hInv rfl
        dsimp only at hi ⊢
        rwa [h2, ← h1]
      · have hbltF : Nat.blt B INIT_LIM = false :=
          Bool.eq_false_iff.mpr fun hc => hBlt (Nat.blt_eq.mp hc)
        simp only [hbltF, Bool.false_eq_true, ite_false]
        have hBGe : INIT_LIM ≤ B := by omega
        have hB4096 : 4096 ≤ B := by unfold INIT_LIM at hBGe; exact hBGe
        have hnBits : Nat.shiftLeft 1 leafExp = 2 ^ leafExp := by rw [nat_shiftLeft_mul, one_mul]
        have hW : Nat.shiftLeft (Nat.shiftLeft 1 leafExp) 1 = 2 ^ (leafExp + 1) := by
          rw [hnBits, nat_shiftLeft_mul, pow_one, pow_succ]
        have hB'Eq : Nat.add B (Nat.shiftLeft (Nat.shiftLeft 1 leafExp) 1) = B + 2 ^ (leafExp + 1) := by
          rw [nat_add_eq, hW]
        set nBits := 2 ^ leafExp
        set W := 2 ^ (leafExp + 1)
        set B' := B + W
        set allOnes := Nat.sub (Nat.shiftLeft 1 nBits) 1
        set primeBits := Nat.sub allOnes (Nat.land compBits allOnes)
        set c := popPow2 leafExp primeBits
        set lgPair := logStep40 lgLo lgHi B W
        set popRes := popPPUpTo B' pp (Nat.add psiLo (Nat.mul c lgLo)) (Nat.add psiHi (Nat.mul c lgPair.hi))
        have hAllOnes : allOnes = 2 ^ nBits - 1 := by
          dsimp only [allOnes]; rw [nat_sub_eq, nat_shiftLeft_mul, one_mul]
        have hPrimeTest : ∀ j < nBits, primeBits.testBit j = !compBits.testBit j := by
          intro j hj
          have hsub : primeBits = (2 ^ nBits - 1) - (compBits % 2 ^ nBits) := by
            dsimp only [primeBits]; rw [nat_sub_eq, nat_land_eq_and, hAllOnes, Nat.and_two_pow_sub_one_eq_mod]
          rw [hsub, testBit_two_pow_sub_one_sub nBits (compBits % 2 ^ nBits) j
            (Nat.mod_lt compBits (by positivity)) hj, Nat.testBit_mod_two_pow]
          simp [hj]
        have hcEq : c = ((Finset.Ioc B B').filter Nat.Prime).card := by
          dsimp only [c]
          rw [popPow2_sound]
          unfold bitCount
          have hsumCard : (Finset.range nBits).sum (fun j => if primeBits.testBit j then 1 else 0) =
              ((Finset.range nBits).filter (fun j => Nat.Prime (B + 2 * j + 1))).card := by
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjLt : j < nBits := Finset.mem_range.mp hj
            rw [hPrimeTest j hjLt]
            have hmp := hMask j hjLt hBGe
            by_cases hpr : Nat.Prime (B + 2 * j + 1)
            · rw [hmp.mpr hpr]; simp [hpr]
            · have hct : compBits.testBit j = true := by
                by_contra h; exact hpr (hmp.mp (Bool.eq_false_iff.mpr h))
              rw [hct]; simp [hpr]
          rw [hsumCard]
          refine Finset.card_bij (fun j _ => B + 2 * j + 1) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hj ⊢
            refine ⟨⟨by omega, ?_⟩, hj.2⟩
            have : W = 2 * nBits := by dsimp only [W, nBits]; rw [pow_succ']
            omega
          · intro j1 _ j2 _ heq; omega
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hm ⊢
            have hmOdd : m % 2 = 1 := by
              by_contra h
              have h2d : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
              rcases hm.2.eq_one_or_self_of_dvd 2 h2d with h1 | h2 <;> omega
            have hW2 : W = 2 * nBits := by dsimp only [W, nBits]; rw [pow_succ']
            refine ⟨(m - B - 1) / 2, ⟨by omega, ?_⟩, by omega⟩
            simpa [show B + 2 * ((m - B - 1) / 2) + 1 = m by omega] using hm.2
        have hInv0 := hInv rfl
        have heffB : max INIT_LIM B = B := max_eq_right hBGe
        have heffB' : max INIT_LIM B' = B' := max_eq_right (by omega)
        dsimp only at hInv0
        rw [heffB] at hInv0
        obtain ⟨hPsiLo0, hPsiHi0, hLgLo0, hLgHi0, hpw0, hpp1, hpp2, hBnd0⟩ := hInv0
        have hLogNext := logStep40_sound (W := W) (by omega : 0 < B) hLgLo0 hLgHi0
        have hPop := popPPUpTo_spec (hi := B') pp (Nat.add psiLo (Nat.mul c lgLo))
          (Nat.add psiHi (Nat.mul c lgPair.hi)) hpw0 (fun e he => (hpp1 e he).2.2.2)
        have hPrimeSumBounds :
            (c : ℝ) * ((lgLo : ℝ) / Q40R) ≤ ∑ m ∈ (Finset.Ioc B B').filter Nat.Prime, Λ m ∧
            ∑ m ∈ (Finset.Ioc B B').filter Nat.Prime, Λ m ≤ (c : ℝ) * ((lgPair.hi : ℝ) / Q40R) := by
          have hcard : (c : ℝ) = (((Finset.Ioc B B').filter Nat.Prime).card : ℝ) := by exact_mod_cast hcEq
          rw [hcard]
          constructor
          · calc (((Finset.Ioc B B').filter Nat.Prime).card : ℝ) * ((lgLo : ℝ) / Q40R)
                = ∑ _m ∈ (Finset.Ioc B B').filter Nat.Prime, ((lgLo : ℝ) / Q40R) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ m ∈ (Finset.Ioc B B').filter Nat.Prime, Λ m := by
                  refine Finset.sum_le_sum fun m hm => ?_
                  simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
                  rw [vonMangoldt_apply_prime hm.2]
                  exact hLgLo0.trans (Real.log_le_log (by exact_mod_cast (show 0 < B by omega))
                    (by exact_mod_cast hm.1.1.le))
          · calc ∑ m ∈ (Finset.Ioc B B').filter Nat.Prime, Λ m
                ≤ ∑ _m ∈ (Finset.Ioc B B').filter Nat.Prime, ((lgPair.hi : ℝ) / Q40R) := by
                  refine Finset.sum_le_sum fun m hm => ?_
                  simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
                  rw [vonMangoldt_apply_prime hm.2]
                  exact (Real.log_le_log (by exact_mod_cast (show 0 < m by omega))
                    (by exact_mod_cast hm.1.2)).trans hLogNext.2
              _ = (((Finset.Ioc B B').filter Nat.Prime).card : ℝ) * ((lgPair.hi : ℝ) / Q40R) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
        have hIocDecomp : ∑ m ∈ Finset.Ioc B B', Λ m =
            (∑ m ∈ (Finset.Ioc B B').filter Nat.Prime, Λ m) +
            (∑ m ∈ (Finset.Ioc B B').filter isHigherPP, Λ m) := by
          classical
          have hdisj : Disjoint ((Finset.Ioc B B').filter Nat.Prime)
              ((Finset.Ioc B B').filter isHigherPP) := by
            rw [Finset.disjoint_left]
            intro m h1 h2
            exact (isHigherPP_iff_primePow_not_prime.mp (Finset.mem_filter.mp h2).2).2
              (Finset.mem_filter.mp h1).2
          rw [← Finset.sum_union hdisj]
          symm
          refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
          intro m hm hnot
          simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and] at hnot
          by_cases hppM : IsPrimePow m
          · exfalso
            by_cases hpr : m.Prime
            · exact hnot.1 hm hpr
            · exact hnot.2 hm (isHigherPP_iff_primePow_not_prime.mpr ⟨hppM, hpr⟩)
          · exact vonMangoldt_eq_zero_iff.mpr hppM
        have hPPSumEq : ((pp.filter (fun e => decide (e.pk ≤ B'))).map (fun e => Λ e.pk)).sum =
            ∑ m ∈ (Finset.Ioc B B').filter isHigherPP, Λ m :=
          list_sum_eq_finset_sum_higherPP hpw0 (fun e he => ⟨(hpp1 e he).1, (hpp1 e he).2.2.1⟩)
            (fun m hm1 hm2 hmh => hpp2 m hm1 (hm2.trans hB'Le) hmh)
        have hPsiLo' : (popRes.psiLo : ℝ) / Q40R ≤ Chebyshev.psi (B' : ℝ) := by
          have h1 := hPop.2.2.2.2.1
          have hadd : ((Nat.add psiLo (Nat.mul c lgLo) : ℕ) : ℝ) / Q40R =
              (psiLo : ℝ) / Q40R + (c : ℝ) * ((lgLo : ℝ) / Q40R) := by
            rw [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
          rw [hPPSumEq] at h1
          rw [psi_Ioc_split (show B ≤ B' by omega), hIocDecomp]
          linarith only [h1, hadd, hPsiLo0, hPrimeSumBounds.1]
        have hPsiHi' : Chebyshev.psi (B' : ℝ) ≤ (popRes.psiHi : ℝ) / Q40R := by
          have h2 := hPop.2.2.2.2.2
          have hadd : ((Nat.add psiHi (Nat.mul c lgPair.hi) : ℕ) : ℝ) / Q40R =
              (psiHi : ℝ) / Q40R + (c : ℝ) * ((lgPair.hi : ℝ) / Q40R) := by
            rw [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
          rw [hPPSumEq] at h2
          rw [psi_Ioc_split (show B ≤ B' by omega), hIocDecomp]
          linarith only [h2, hadd, hPsiHi0, hPrimeSumBounds.2]
        have hppInv1 : ∀ e ∈ popRes.pp, B' < e.pk ∧ e.pk ≤ maxN ∧ isHigherPP e.pk ∧
            (e.lgLo : ℝ) / Q40R ≤ Λ e.pk ∧ Λ e.pk ≤ (e.lgHi : ℝ) / Q40R := by
          intro e he
          have h0 := hpp1 e (hPop.2.2.2.1 e he)
          exact ⟨hPop.2.1 e he, h0.2.1, h0.2.2.1, h0.2.2.2⟩
        have hppInv2 : ∀ m, B' < m → m ≤ maxN → isHigherPP m → ∃ e ∈ popRes.pp, e.pk = m := by
          intro m hm1 hm2 hmh
          obtain ⟨e, hepp, rfl⟩ := hpp2 m (by omega) hm2 hmh
          rcases (hPop.2.2.1 e).mp hepp with ⟨_, hele⟩ | heres
          · omega
          · exact ⟨e, heres, rfl⟩
        -- Now match the exact structure returned by `stepLeaf` without unfolding `logStep40` or `popPPUpTo`
        have hW' : Nat.shiftLeft nBits 1 = W := by
          dsimp only [nBits, W]; rw [nat_shiftLeft_mul, pow_one, pow_succ]
        have hB'Eq' : Nat.add B W = B' := nat_add_eq _ _
        rw [hnBits, hW', hB'Eq']
        change WalkInv maxN checkFrom B'
          (if !(Nat.ble popRes.psiLo popRes.psiHi && Nat.ble lgPair.lo lgPair.hi) then
            WalkState.mk popRes.psiLo popRes.psiHi lgPair.lo lgPair.hi popRes.pp false
           else if Nat.blt B checkFrom then
            WalkState.mk popRes.psiLo popRes.psiHi lgPair.lo lgPair.hi popRes.pp true
           else
            let dUp := Nat.sub popRes.psiHi (Nat.shiftLeft B 40)
            let dDn := Nat.sub (Nat.shiftLeft B' 40) psiLo
            let okUp := Nat.ble (Nat.mul 2500 (Nat.mul dUp dUp)) (Nat.mul 2209 (Nat.shiftLeft B 80))
            let okDn := Nat.ble (Nat.mul 2500 (Nat.mul dDn dDn)) (Nat.mul 2209 (Nat.shiftLeft B' 80))
            WalkState.mk popRes.psiLo popRes.psiHi lgPair.lo lgPair.hi popRes.pp (okUp && okDn))
        by_cases hst : (Nat.ble popRes.psiLo popRes.psiHi && Nat.ble lgPair.lo lgPair.hi) = false
        · simp only [hst, Bool.not_false, ite_true]
          intro h; simp at h
        · have hstT : (Nat.ble popRes.psiLo popRes.psiHi && Nat.ble lgPair.lo lgPair.hi) = true :=
            Bool.eq_true_of_not_eq_false hst
          simp only [hstT, Bool.not_true, Bool.false_eq_true, ite_false]
          by_cases hBchk : B < checkFrom
          · simp only [Nat.blt_eq.mpr hBchk, ite_true]
            intro _
            dsimp only
            rw [heffB']
            refine ⟨hPsiLo', hPsiHi', hLogNext.1, hLogNext.2, hPop.1, hppInv1, hppInv2, fun hge => ?_⟩
            have hEq : B' = checkFrom := le_antisymm (hAlignCheck hBchk) hge
            rw [hEq]
            intro x hx1 hx2; linarith
          · have hchkF : Nat.blt B checkFrom = false :=
              Bool.eq_false_iff.mpr fun hc => hBchk (Nat.blt_eq.mp hc)
            simp only [hchkF, Bool.false_eq_true, ite_false]
            intro hokBoth
            simp only [Bool.and_eq_true] at hokBoth
            dsimp only
            rw [heffB']
            refine ⟨hPsiLo', hPsiHi', hLogNext.1, hLogNext.2, hPop.1, hppInv1, hppInv2, fun _ => ?_⟩
            have hUpR := sq_check_up_sound hokBoth.1
            have hDnR := sq_check_dn_sound hokBoth.2
            have hBlock : Buthe.PsiBoundOn B B' :=
              psiBoundOn_of_block_bounds (by omega) (by omega)
                (hPsiHi'.trans hUpR) (hDnR.trans hPsiLo0)
            exact psiBoundOn_append (hBnd0 (by omega)) hBlock

private theorem walkTree_sound {maxN checkFrom leafExp : ℕ}
    (hCheckGe : INIT_LIM ≤ checkFrom)
    (hDivInit : 2 ^ (leafExp + 1) ∣ INIT_LIM) :
    ∀ (d B compBits : ℕ) (st : WalkState),
      (checkFrom ≤ B ∨ 2 ^ (leafExp + 1) ∣ checkFrom) →
      2 ^ (leafExp + 1) ∣ B →
      B + 2 ^ (leafExp + d + 1) ≤ maxN →
      (∀ j < 2 ^ (leafExp + d), INIT_LIM ≤ B + 2 * j →
        (compBits.testBit j = false ↔ Nat.Prime (B + 2 * j + 1))) →
      WalkInv maxN checkFrom B st →
      WalkInv maxN checkFrom (B + 2 ^ (leafExp + d + 1))
        (walkTree INIT_LIM checkFrom leafExp d B compBits st)
  | 0, B, compBits, st, hCheckAlign, hDivB, hLe, hMask, hInv => by
    unfold walkTree
    simp only [Nat.add_zero] at hLe hMask ⊢
    have hW2 : 2 ∣ 2 ^ (leafExp + 1) := ⟨2 ^ leafExp, by rw [pow_succ']⟩
    have hBEven : B % 2 = 0 := Nat.mod_eq_zero_of_dvd (hW2.trans hDivB)
    have hAlign : ∀ A : ℕ, 2 ^ (leafExp + 1) ∣ A → B < A → B + 2 ^ (leafExp + 1) ≤ A := by
      intro A ⟨kA, hkA⟩ hlt
      rcases hDivB with ⟨kB, hkB⟩
      have hklt : kB < kA := by
        by_contra h
        have : kA ≤ kB := by omega
        have : A ≤ B := by rw [hkA, hkB]; exact Nat.mul_le_mul_left _ this
        omega
      have : kB + 1 ≤ kA := by omega
      calc B + 2 ^ (leafExp + 1) = 2 ^ (leafExp + 1) * (kB + 1) := by rw [hkB]; ring
        _ ≤ 2 ^ (leafExp + 1) * kA := Nat.mul_le_mul_left _ this
        _ = A := hkA.symm
    have hAlignCheck : B < checkFrom → B + 2 ^ (leafExp + 1) ≤ checkFrom := by
      intro hlt
      rcases hCheckAlign with hge | hdiv
      · omega
      · exact hAlign checkFrom hdiv hlt
    exact stepLeaf_sound hBEven (hAlign INIT_LIM hDivInit) hAlignCheck
      hCheckGe hLe (fun j hj hBge => hMask j hj (by omega)) hInv
  | d + 1, B, compBits, st, hCheckAlign, hDivB, hLe, hMask, hInv => by
    cases st with
    | mk psiLo psiHi lgLo lgHi pp ok =>
      unfold walkTree
      cases ok with
      | false =>
        intro h; simp at h
      | true =>
        dsimp only
        have hHalfBits : Nat.shiftLeft 1 (Nat.add leafExp d) = 2 ^ (leafExp + d) := by
          rw [nat_shiftLeft_mul, nat_add_eq, one_mul]
        have hHalfW : Nat.shiftLeft (Nat.shiftLeft 1 (Nat.add leafExp d)) 1 = 2 ^ (leafExp + d + 1) := by
          rw [hHalfBits, nat_shiftLeft_mul, pow_one, pow_succ]
        have hMaskLo : Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 (Nat.add leafExp d))) 1 =
            2 ^ (2 ^ (leafExp + d)) - 1 := by
          rw [nat_sub_eq, hHalfBits, nat_shiftLeft_mul, one_mul]
        have hPow2 : 2 ^ (leafExp + (d + 1) + 1) = 2 ^ (leafExp + d + 1) + 2 ^ (leafExp + d + 1) := by
          rw [show leafExp + (d + 1) + 1 = (leafExp + d + 1) + 1 by omega, pow_succ]; ring
        have hPowHalf : 2 ^ (leafExp + d + 1) = 2 * 2 ^ (leafExp + d) := by rw [pow_succ']
        have hMaskL : ∀ j < 2 ^ (leafExp + d), INIT_LIM ≤ B + 2 * j →
            ((Nat.land compBits (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 (Nat.add leafExp d))) 1)).testBit j = false ↔
              Nat.Prime (B + 2 * j + 1)) := by
          intro j hj hge
          rw [nat_land_eq_and, hMaskLo, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
          simp only [hj, decide_true, Bool.true_and]
          have hj2 : j < 2 ^ (leafExp + (d + 1)) := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) (by omega))
          exact hMask j hj2 hge
        have hInvL := walkTree_sound hCheckGe hDivInit d B
          (Nat.land compBits (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 (Nat.add leafExp d))) 1))
          ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩ hCheckAlign hDivB (by omega) hMaskL hInv
        have hDivMid : 2 ^ (leafExp + 1) ∣ B + 2 ^ (leafExp + d + 1) := by
          refine dvd_add hDivB ?_
          exact Nat.pow_dvd_pow 2 (by omega)
        have hCheckAlignR : checkFrom ≤ B + 2 ^ (leafExp + d + 1) ∨ 2 ^ (leafExp + 1) ∣ checkFrom :=
          hCheckAlign.imp (fun h => by omega) id
        have hB2Eq : Nat.add B (Nat.shiftLeft (Nat.shiftLeft 1 (Nat.add leafExp d)) 1) =
            B + 2 ^ (leafExp + d + 1) := by rw [nat_add_eq, hHalfW]
        have hMaskR : ∀ j < 2 ^ (leafExp + d), INIT_LIM ≤ (B + 2 ^ (leafExp + d + 1)) + 2 * j →
            ((Nat.shiftRight compBits (Nat.shiftLeft 1 (Nat.add leafExp d))).testBit j = false ↔
              Nat.Prime ((B + 2 ^ (leafExp + d + 1)) + 2 * j + 1)) := by
          intro j hj hge
          rw [hHalfBits]
          have hsr : (Nat.shiftRight compBits (2 ^ (leafExp + d))).testBit j =
              compBits.testBit (2 ^ (leafExp + d) + j) := by
            rw [nat_shiftRight_eq, Nat.testBit_shiftRight]
          rw [hsr]
          have hj2 : 2 ^ (leafExp + d) + j < 2 ^ (leafExp + (d + 1)) := by
            rw [show leafExp + (d + 1) = (leafExp + d) + 1 by omega, pow_succ]; omega
          have hidx : B + 2 * (2 ^ (leafExp + d) + j) + 1 = (B + 2 ^ (leafExp + d + 1)) + 2 * j + 1 := by
            rw [hPowHalf]; ring
          rw [← hidx]
          exact hMask (2 ^ (leafExp + d) + j) hj2 (by omega)
        have hInvR := walkTree_sound hCheckGe hDivInit d (B + 2 ^ (leafExp + d + 1))
          (Nat.shiftRight compBits (Nat.shiftLeft 1 (Nat.add leafExp d))) _
          hCheckAlignR hDivMid (by omega) hMaskR hInvL
        rw [hB2Eq]
        have hEnd : B + 2 ^ (leafExp + d + 1) + 2 ^ (leafExp + d + 1) =
            B + 2 ^ (leafExp + (d + 1) + 1) := by rw [hPow2]; omega
        rwa [hEnd] at hInvR

private theorem segLeafExp_le_8 (segIdx : ℕ) : segLeafExp segIdx ≤ 8 := by
  unfold segLeafExp
  split_ifs <;> omega

private theorem segLeafExp_zero : segLeafExp 0 = 3 := by
  unfold segLeafExp; rfl

private theorem runOneSegment_sound {oddPrimes : List ℕ} {maxN segIdx : ℕ} {st : WalkState}
    (hOps1 : ∀ d ∈ oddPrimes, 3 ≤ d ∧ d % 2 = 1 ∧ d.Prime)
    (hOps2 : ∀ p, 3 ≤ p → p % 2 = 1 → p.Prime → p * p ≤ maxN → p ∈ oddPrimes)
    (hSegLe : (segIdx + 1) * SEG_W ≤ maxN)
    (hInv : WalkInv maxN 10000 (segIdx * SEG_W) st) :
    WalkInv maxN 10000 ((segIdx + 1) * SEG_W) (runOneSegment oddPrimes 10000 segIdx st) := by
  cases st with
  | mk psiLo psiHi lgLo lgHi pp ok =>
    unfold runOneSegment
    cases ok with
    | false => intro h; simp at h
    | true =>
      dsimp only
      set segStart := Nat.mul segIdx SEG_W
      set leafExp := segLeafExp segIdx
      set depth := Nat.sub SEG_EXP leafExp
      have hSegStart : segStart = segIdx * SEG_W := nat_mul_eq _ _
      have hle8 : leafExp ≤ 8 := segLeafExp_le_8 segIdx
      have hExpSum : leafExp + depth = SEG_EXP := by
        dsimp only [depth]; rw [nat_sub_eq]; unfold SEG_EXP; omega
      have hPowBits : 2 ^ (leafExp + depth) = SEG_BITS := by rw [hExpSum]; decide
      have hPowSeg : 2 ^ (leafExp + depth + 1) = SEG_W := by rw [hExpSum]; decide
      have hDivInit : 2 ^ (leafExp + 1) ∣ INIT_LIM := by
        rw [show INIT_LIM = 2 ^ 12 by decide]
        exact Nat.pow_dvd_pow 2 (by omega)
      have hDivSegW : 2 ^ (leafExp + 1) ∣ SEG_W := by
        rw [show SEG_W = 2 ^ 16 by decide]
        exact Nat.pow_dvd_pow 2 (by omega)
      have hDivStart : 2 ^ (leafExp + 1) ∣ segStart := by
        rw [hSegStart]; exact dvd_mul_of_dvd_right hDivSegW segIdx
      have hCheckAlign : 10000 ≤ segStart ∨ 2 ^ (leafExp + 1) ∣ 10000 := by
        by_cases hs0 : segIdx = 0
        · right
          have hl3 : leafExp = 3 := by dsimp only [leafExp]; rw [hs0]; exact segLeafExp_zero
          rw [hl3]; decide
        · left
          have h1 : 1 ≤ segIdx := by omega
          rw [hSegStart]; unfold SEG_W; nlinarith
      have hStartEven : segStart % 2 = 0 := by
        rw [hSegStart]; unfold SEG_W; omega
      have hMask : ∀ j < 2 ^ (leafExp + depth), INIT_LIM ≤ segStart + 2 * j →
          ((buildSegCompMask segStart SEG_BITS oddPrimes 0).testBit j = false ↔
            Nat.Prime (segStart + 2 * j + 1)) := by
        intro j hj hge
        have hjBits : j < SEG_BITS := hPowBits ▸ hj
        have htb := buildSegCompMask_testBit hStartEven hjBits oddPrimes 0
          (fun d hd => ⟨(hOps1 d hd).1, (hOps1 d hd).2.1⟩)
        rw [Nat.zero_testBit] at htb
        set n := segStart + 2 * j + 1
        have hn3 : 3 ≤ n := by dsimp only [n]; unfold INIT_LIM at hge; omega
        have hnOdd : n % 2 = 1 := by dsimp only [n]; omega
        have hnLe : n ≤ maxN := by
          have : n ≤ (segIdx + 1) * SEG_W := by
            dsimp only [n]; rw [hSegStart]; unfold SEG_BITS at hjBits; unfold SEG_W; omega
          exact this.trans hSegLe
        rw [Bool.eq_false_iff, ne_eq, htb]
        simp only [Bool.false_eq_true, false_or, not_exists, not_and]
        constructor
        · intro hno
          rw [odd_prime_iff_no_odd_dvd hn3 hnOdd]
          intro d hd3 hdOdd hd2 hdvd
          set p := d.minFac
          have hpP : p.Prime := Nat.minFac_prime (by omega)
          have hpDvdD : p ∣ d := Nat.minFac_dvd d
          have hpDvdN : p ∣ n := hpDvdD.trans hdvd
          have hpOdd : p % 2 = 1 := by
            by_contra h
            have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
            have h2d : 2 ∣ d := h2p.trans hpDvdD
            have := Nat.mod_eq_zero_of_dvd h2d
            omega
          have hp3 : 3 ≤ p := by have := hpP.two_le; omega
          have hpLeD : p ≤ d := Nat.minFac_le (by omega)
          have hpSqN : p * p ≤ n := le_trans (Nat.mul_le_mul hpLeD hpLeD) hd2
          have hpMem : p ∈ oddPrimes := hOps2 p hp3 hpOdd hpP (hpSqN.trans hnLe)
          exact hno p hpMem hpSqN hpDvdN
        · intro hpr d hd hd2 hdvd
          have hdInfo := hOps1 d hd
          exact (odd_prime_iff_no_odd_dvd hn3 hnOdd).mp hpr d hdInfo.1 hdInfo.2.1 hd2 hdvd
      have hWalk := walkTree_sound (maxN := maxN) (checkFrom := 10000) (leafExp := leafExp)
        (by decide) hDivInit depth segStart (buildSegCompMask segStart SEG_BITS oddPrimes 0)
        ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩ hCheckAlign hDivStart
        (by rw [hSegStart, hPowSeg]; nlinarith) hMask (by rw [hSegStart]; exact hInv)
      have hEnd : segStart + 2 ^ (leafExp + depth + 1) = (segIdx + 1) * SEG_W := by
        rw [hSegStart, hPowSeg]; ring
      rwa [hEnd] at hWalk

private theorem runSegmentsAux_zero (oddPrimes : List ℕ) (checkFrom segIdx : ℕ) (st : WalkState) :
    runSegmentsAux oddPrimes checkFrom 0 segIdx st = st := rfl

private theorem runSegmentsAux_succ (oddPrimes : List ℕ) (checkFrom rem segIdx : ℕ) (st : WalkState) :
    runSegmentsAux oddPrimes checkFrom (rem + 1) segIdx st =
      runSegmentsAux oddPrimes checkFrom rem (segIdx + 1) (runOneSegment oddPrimes checkFrom segIdx st) := rfl

private theorem runSegmentsAux_sound {oddPrimes : List ℕ} {maxN : ℕ}
    (hOps1 : ∀ d ∈ oddPrimes, 3 ≤ d ∧ d % 2 = 1 ∧ d.Prime)
    (hOps2 : ∀ p, 3 ≤ p → p % 2 = 1 → p.Prime → p * p ≤ maxN → p ∈ oddPrimes)
    (rem : ℕ) :
    ∀ (segIdx : ℕ) (st : WalkState),
      (segIdx + rem) * SEG_W ≤ maxN →
      WalkInv maxN 10000 (segIdx * SEG_W) st →
      WalkInv maxN 10000 ((segIdx + rem) * SEG_W) (runSegmentsAux oddPrimes 10000 rem segIdx st) := by
  induction rem with
  | zero =>
    intro segIdx st _ hInv
    rw [runSegmentsAux_zero, Nat.add_zero]
    exact hInv
  | succ rem ih =>
    intro segIdx st hLe hInv
    rw [runSegmentsAux_succ]
    have h1Le : (segIdx + 1) * SEG_W ≤ maxN :=
      le_trans (Nat.mul_le_mul_right SEG_W (by omega)) hLe
    have h1 := runOneSegment_sound hOps1 hOps2 h1Le hInv
    have hidx : (segIdx + 1 + rem) * SEG_W = (segIdx + (rem + 1)) * SEG_W := by ring
    have h2 := ih (segIdx + 1) (runOneSegment oddPrimes 10000 segIdx st) (by rw [hidx]; exact hLe) h1
    rwa [hidx] at h2

private theorem checkPsiBitmaskSieve_ok_extract (numSegs : ℕ)
    (h1 : 1 ≤ numSegs) (h2 : numSegs ≤ 256)
    (s : InitState) (hs : initSmall4096 (numSegs * SEG_W) = s)
    (hok : checkPsiBitmaskSieve numSegs = true) :
    (runSegmentsAux s.oddPrimes 10000 numSegs 0
      ⟨s.psiLo, s.psiHi, s.lgLo, s.lgHi, s.pp, true⟩).ok = true := by
  unfold checkPsiBitmaskSieve at hok
  have hbf : (Nat.beq numSegs 0 || Nat.blt 256 numSegs) = false := by
    rw [Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff,
      ne_eq, ne_eq, Nat.beq_eq, Nat.blt_eq]
    omega
  simp only [hbf, Bool.false_eq_true, ite_false] at hok
  rw [nat_mul_eq, hs] at hok
  cases s with
  | mk psiLo psiHi lgLo lgHi oddPrimes pp =>
    dsimp only at hok
    generalize runSegmentsAux oddPrimes 10000 numSegs 0 ⟨psiLo, psiHi, lgLo, lgHi, pp, true⟩ = w at hok ⊢
    cases w
    exact hok

/-- **Master Soundness Theorem for `Stage3MidRangeKernel.checkPsiBitmaskSieve`**:
    For ANY `numSegs` (`1 ≤ numSegs ≤ 256`), if `checkPsiBitmaskSieve numSegs = true`,
    then `|Chebyshev.psi x - x| ≤ 47/50 * √x` holds unconditionally for ALL real
    `x ∈ (10000, numSegs * 65536]`. -/
theorem checkPsiBitmaskSieve_sound {numSegs : ℕ}
    (hok : checkPsiBitmaskSieve numSegs = true) :
    Buthe.PsiBoundOn 10000 (numSegs * 65536) := by
  by_cases hbad : numSegs = 0 ∨ 256 < numSegs
  · exfalso
    unfold checkPsiBitmaskSieve at hok
    have hbt : (Nat.beq numSegs 0 || Nat.blt 256 numSegs) = true := by
      rw [Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq]; exact hbad
    simp only [hbt, ite_true] at hok; cases hok
  · have hpos : 1 ≤ numSegs := by omega
    have h256 : numSegs ≤ 256 := by omega
    have hIM : INIT_LIM ≤ numSegs * SEG_W := by unfold INIT_LIM SEG_W; nlinarith
    have hMaxLe : numSegs * SEG_W ≤ INIT_LIM * INIT_LIM := by unfold INIT_LIM SEG_W; nlinarith
    have hInit0 := initSmall4096_sound (maxN := numSegs * SEG_W) hIM hMaxLe
    change (fun st : InitState =>
        (st.psiLo : ℝ) / Q40R ≤ Chebyshev.psi (INIT_LIM : ℝ) ∧
        Chebyshev.psi (INIT_LIM : ℝ) ≤ (st.psiHi : ℝ) / Q40R ∧
        (st.lgLo : ℝ) / Q40R ≤ Real.log (INIT_LIM : ℝ) ∧
        Real.log (INIT_LIM : ℝ) ≤ (st.lgHi : ℝ) / Q40R ∧
        (∀ d ∈ st.oddPrimes, 3 ≤ d ∧ d % 2 = 1 ∧ d.Prime) ∧
        (∀ p, 3 ≤ p → p % 2 = 1 → p.Prime → p * p ≤ numSegs * SEG_W → p ∈ st.oddPrimes) ∧
        st.pp.Pairwise (fun a b => a.pk < b.pk) ∧
        (∀ e ∈ st.pp, INIT_LIM < e.pk ∧ e.pk ≤ numSegs * SEG_W ∧ isHigherPP e.pk ∧
          (e.lgLo : ℝ) / Q40R ≤ Λ e.pk ∧ Λ e.pk ≤ (e.lgHi : ℝ) / Q40R) ∧
        (∀ m, INIT_LIM < m → m ≤ numSegs * SEG_W → isHigherPP m → ∃ e ∈ st.pp, e.pk = m))
      (initSmall4096 (numSegs * SEG_W)) at hInit0
    generalize hStEq : initSmall4096 (numSegs * SEG_W) = stInit at hInit0
    have hInv0 : WalkInv (numSegs * SEG_W) 10000 (0 * SEG_W)
        ⟨stInit.psiLo, stInit.psiHi, stInit.lgLo, stInit.lgHi, stInit.pp, true⟩ := by
      intro _
      dsimp only
      rw [Nat.zero_mul, max_eq_left (Nat.zero_le _)]
      refine ⟨hInit0.1, hInit0.2.1, hInit0.2.2.1, hInit0.2.2.2.1,
        hInit0.2.2.2.2.2.2.1, hInit0.2.2.2.2.2.2.2.1, hInit0.2.2.2.2.2.2.2.2, fun hge => ?_⟩
      exfalso; unfold INIT_LIM at hge; omega
    have hRun := runSegmentsAux_sound hInit0.2.2.2.2.1 hInit0.2.2.2.2.2.1
      numSegs 0 ⟨stInit.psiLo, stInit.psiHi, stInit.lgLo, stInit.lgHi, stInit.pp, true⟩
      (by rw [Nat.zero_add]) hInv0
    have hFinalOk := checkPsiBitmaskSieve_ok_extract numSegs hpos h256 stInit hStEq hok
    have hRes : (10000 : ℕ) ≤ max INIT_LIM ((0 + numSegs) * SEG_W) →
        Buthe.PsiBoundOn 10000 (max INIT_LIM ((0 + numSegs) * SEG_W)) :=
      (hRun hFinalOk).2.2.2.2.2.2.2
    rw [Nat.zero_add, max_eq_right (by unfold INIT_LIM SEG_W; nlinarith)] at hRes
    have hBound := hRes (by unfold SEG_W; nlinarith)
    unfold SEG_W at hBound
    exact hBound

/-! ### 6. Closed Unconditional `Buthe.PsiBoundOn 11 2097152` Theorems (`> 2 × 10^6`) -/

/-- Closed unconditional bound `|ψ(x) - x| ≤ 47/50 √x` for ALL real `x ∈ (10000, 2097152]`. -/
theorem psiBoundOn_10000_2097152 : Buthe.PsiBoundOn 10000 2097152 := by
  have h := checkPsiBitmaskSieve_sound psiSieve_10000_2097152_ok
  simpa only [show 32 * 65536 = 2097152 by norm_num] using h

/-- **Main Closed Unconditional Base-Range Extension (`209×` beyond `10,000`)**:
    `|Chebyshev.psi x - x| ≤ 47/50 * √x` for ALL real `x ∈ (11, 2097152]`, glued seamlessly onto
    `Stage3PsiBase.psiBoundOn_11_10000` via `FullRHAnalytic.psiBoundOn_append`! -/
theorem psiBoundOn_11_2097152 : Buthe.PsiBoundOn 11 2097152 :=
  psiBoundOn_append Stage3PsiBase.psiBoundOn_11_10000 psiBoundOn_10000_2097152

/-- Clean decimal milestone: `|Chebyshev.psi x - x| ≤ 47/50 * √x` for ALL real `x ∈ (11, 2000000]`. -/
theorem psiBoundOn_11_2000000 : Buthe.PsiBoundOn 11 2000000 :=
  psiBoundOn_mono (by norm_num) (by norm_num) psiBoundOn_11_2097152

/-- Clean decimal milestone: `|Chebyshev.psi x - x| ≤ 47/50 * √x` for ALL real `x ∈ (11, 1000000]`. -/
theorem psiBoundOn_11_1000000 : Buthe.PsiBoundOn 11 1000000 :=
  psiBoundOn_mono (by norm_num) (by norm_num) psiBoundOn_11_2097152

/-! ### 7. General Reusable Mid-Range Gluing Theorems (`(2 × 10^6, 10^{18}]`) -/

/-- **General Reusable Graham–Vaaler Mid-Range Bridge (under OpenAI Family 384 / Full RH)**:
    Parameterizes arbitrary `[lo, hi]` (`3 ≤ lo`), arbitrary tunable `H ≥ 200`, and arbitrary
    weighted midpoint-error bound `midErr` (supplied e.g. by `Stage3BandlimitedEndToEnd.gvMidErrConstWeighted_grouped_sound`),
    coupling the exact local static shift `√x * (b_+(2π/H) - 1)` (resp. `1 - b_-`) with `-gvBoxSumM`
    (resp. `+gvBoxSumm`) and `gvErrConst / √x` AT THE SAME POINT `x`. -/
theorem psiBoundOn_midRange_of_gvBandlimited_OAI_RH
    {lo hi H : ℕ} {midErr : ℝ}
    (hlo : 3 ≤ lo)
    (hH : 200 ≤ (H : ℝ))
    {boxes : List Buthe.ZeroBox}
    (hval : ValidWideZeroList 0 H boxes)
    (hmid : gvMidErrConstWeighted (H : ℝ) boxes (Real.log (hi : ℝ)) ≤ midErr)
    (hBound : ∀ x : ℝ, (lo : ℝ) < x → x ≤ (hi : ℝ) →
      let σ := 1 + 1 / Real.log x
      let err := midErr + gvErrConst σ (H : ℝ) x / Real.sqrt x;
      Real.sqrt x * (bernPos (2 * Real.pi / (H : ℝ)) - 1) -
          gvBoxSumM σ (H : ℝ) x boxes + err ≤ 47 / 50 ∧
      Real.sqrt x * (1 - bernNeg (2 * Real.pi / (H : ℝ))) +
          gvBoxSumm σ (H : ℝ) x boxes + err ≤ 47 / 50) :
    Buthe.PsiBoundOn lo hi := by
  refine psiBoundOn_of_validWideZeroList_bandlimited_weighted_OAI_RH hH hval hlo fun x hxLo hxHi => ?_
  have ⟨hU, hD⟩ := hBound x hxLo hxHi
  constructor <;> linarith

/-- **General Reusable Mid-Range Local-Floor Variant (Elementary Rational Static Shift)**:
    Replaces `bernPos (2π/H) - 1` by `31416/10000 / H + 5 / H^2` and `1 - bernNeg (2π/H)` by
    `31416/10000 / H` for any mid-range interval `[lo, hi]` and tunable `H ≥ 200`. -/
theorem psiBoundOn_midRange_localFloor_OAI_RH
    {lo hi H : ℕ} {midErr : ℝ}
    (hlo : 3 ≤ lo)
    (hH : 200 ≤ (H : ℝ))
    {boxes : List Buthe.ZeroBox}
    (hval : ValidWideZeroList 0 H boxes)
    (hmid : gvMidErrConstWeighted (H : ℝ) boxes (Real.log (hi : ℝ)) ≤ midErr)
    (hBound : ∀ x : ℝ, (lo : ℝ) < x → x ≤ (hi : ℝ) →
      let σ := 1 + 1 / Real.log x
      let err := midErr + gvErrConst σ (H : ℝ) x / Real.sqrt x;
      Real.sqrt x * (31416 / 10000 / (H : ℝ) + 5 / (H : ℝ) ^ 2) -
          gvBoxSumM σ (H : ℝ) x boxes + err ≤ 47 / 50 ∧
      Real.sqrt x * (31416 / 10000 / (H : ℝ)) +
          gvBoxSumm σ (H : ℝ) x boxes + err ≤ 47 / 50) :
    Buthe.PsiBoundOn lo hi := by
  refine psiBoundOn_midRange_of_gvBandlimited_OAI_RH hlo hH hval hmid
    fun x hxLo hxHi => ?_
  have hHpos : (0 : ℝ) < (H : ℝ) := by linarith
  have ha_pos : 0 < 2 * Real.pi / (H : ℝ) := by positivity
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have ha_le1 : 2 * Real.pi / (H : ℝ) ≤ 1 := by rw [div_le_one hHpos]; linarith
  have hsq_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hbM : bernPos (2 * Real.pi / (H : ℝ)) - 1 ≤ 31416 / 10000 / (H : ℝ) + 5 / (H : ℝ) ^ 2 := by
    have h1 := bernPos_sub_one_le ha_pos ha_le1
    have h2 : (2 * Real.pi / (H : ℝ)) / 2 ≤ 31416 / 10000 / (H : ℝ) := by
      rw [show (2 * Real.pi / (H : ℝ)) / 2 = Real.pi / (H : ℝ) by ring]
      exact div_le_div_of_nonneg_right hpi.le hHpos.le
    have h3 : (2 * Real.pi / (H : ℝ)) ^ 2 / 8 ≤ 5 / (H : ℝ) ^ 2 := by
      rw [show (2 * Real.pi / (H : ℝ)) ^ 2 / 8 = (Real.pi ^ 2 / 2) / (H : ℝ) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (sq_nonneg _)
    linarith
  have hbm : 1 - bernNeg (2 * Real.pi / (H : ℝ)) ≤ 31416 / 10000 / (H : ℝ) := by
    have h1 := one_sub_bernNeg_le ha_pos
    have h2 : (2 * Real.pi / (H : ℝ)) / 2 ≤ 31416 / 10000 / (H : ℝ) := by
      rw [show (2 * Real.pi / (H : ℝ)) / 2 = Real.pi / (H : ℝ) by ring]
      exact div_le_div_of_nonneg_right hpi.le hHpos.le
    linarith
  have ⟨hU, hD⟩ := hBound x hxLo hxHi
  have hmM := mul_le_mul_of_nonneg_left hbM hsq_nn
  have hmm := mul_le_mul_of_nonneg_left hbm hsq_nn
  constructor <;> linarith

/-- **General Reusable Hann Explicit-Formula Mid-Range Bridge (under OpenAI Family 384 / Full RH)**:
    For lower mid-range decades (e.g. `(2 × 10^6, 10^8]`) where the smooth Hann kernel avoids
    the Graham–Vaaler `37e6 / log x` contour wall and requires ~4–8× fewer zeros than current GV. -/
theorem psiBoundOn_midRange_of_hann_OAI_RH
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 10)
    {H : ℕ} (hH : 530 ≤ (H : ℝ)) (hκ : Real.pi ^ 2 + δ ^ 2 / 4 < (δ * (H : ℝ)) ^ 2)
    {boxes : List Buthe.ZeroBox} (hval : ValidWideZeroList 0 H boxes)
    {lo hi : ℕ} (hlo : 1 ≤ lo)
    (hBound : ∀ x : ℝ, (lo : ℝ) < x → x ≤ (hi : ℝ) →
      let t := Real.log x
      let Tmax := max |Real.log (lo : ℝ) - δ| |Real.log (hi : ℝ) + δ|
      let q : ℝ := (boxes.map fun b => (b.multiplicity : ℝ)).sum
      let tailE := hannTailConstSub δ H q + hannMidErrConstWeighted δ boxes Tmax
      Real.sqrt x * (Real.exp δ * (hannHat δ 1).re - 1) -
          Real.exp (δ / 2) * hannBoxSum δ (t + δ) boxes +
          Real.exp (δ / 2) * tailE + 2 / Real.sqrt x +
          Real.exp (-(3 / 2 : ℝ) * δ) * leftEdgeConst δ / x ^ 2 ≤ 47 / 50 ∧
      Real.sqrt x * (1 - Real.exp (-δ) * (hannHat δ 1).re) +
          Real.exp (-(δ / 2)) * hannBoxSum δ (t - δ) boxes +
          Real.exp (-(δ / 2)) * tailE + 2 / Real.sqrt x +
          Real.exp ((3 / 2 : ℝ) * δ) * leftEdgeConst δ / x ^ 2 ≤ 47 / 50) :
    Buthe.PsiBoundOn lo hi :=
  psiBoundOn_of_validWideZeroList_OAI_RH_tight hδ hδ_le hH hκ hval hlo hBound

/-- Consecutive-interval predicate: every adjacent pair `(a, b)` in a cutpoint list
    satisfies `Buthe.PsiBoundOn a b`. -/
def AdjacentPsiBounds : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => Buthe.PsiBoundOn a b ∧ AdjacentPsiBounds (b :: rest)

/-- **Multi-Decade Chaining Combinator**:
    Glues an arbitrary list of consecutive cutpoints `[lo, c₁, ..., cₖ, hi]` whose adjacent steps
    satisfy `Buthe.PsiBoundOn` into a single `Buthe.PsiBoundOn lo hi`. -/
theorem psiBoundOn_chain :
    ∀ (lo : ℕ) (cuts : List ℕ) (hi : ℕ),
      (cuts = [] → Buthe.PsiBoundOn lo hi) →
      (∀ c rest, cuts = c :: rest →
        Buthe.PsiBoundOn lo c ∧
        AdjacentPsiBounds (c :: rest) ∧
        Buthe.PsiBoundOn ((c :: rest).getLast (List.cons_ne_nil c rest)) hi) →
      Buthe.PsiBoundOn lo hi
  | lo, [], hi, hnil, _ => hnil rfl
  | lo, [c], hi, _, hcons => by
    have ⟨h1, _, hlast⟩ := hcons c [] rfl
    exact psiBoundOn_append h1 hlast
  | lo, c1 :: c2 :: rest, hi, _, hcons => by
    have ⟨h1, hch, hlast⟩ := hcons c1 (c2 :: rest) rfl
    have hmid : Buthe.PsiBoundOn c1 hi :=
      psiBoundOn_chain c1 (c2 :: rest) hi (fun h => by cases h) fun c' r' heq => by
        cases heq
        exact ⟨hch.1, hch.2, hlast⟩
    exact psiBoundOn_append h1 hmid

/-- **Direct Gluing onto Closed Base `(11, 2097152]`**:
    Any future mid-range or full-range theorem `Buthe.PsiBoundOn lo hi` starting at ANY `lo ≤ 2097152`
    (e.g. `lo = 2097152`, `lo = 2000000`, or `lo = 1000000`) immediately closes `Buthe.PsiBoundOn 11 hi`! -/
theorem psiBoundOn_11_of_after_base {lo hi : ℕ} (hlo : lo ≤ 2097152)
    (hMid : Buthe.PsiBoundOn lo hi) :
    Buthe.PsiBoundOn 11 hi :=
  psiBoundOn_append (psiBoundOn_mono le_rfl hlo psiBoundOn_11_2097152) hMid

end Buthe.Opt.Stage3MidRangeEndToEnd


