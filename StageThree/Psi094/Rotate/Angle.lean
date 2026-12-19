import Psi094.Rotate.Kernel
import Opt.OSFFTBridgeTrig

/-! Convert Q128 logarithm and dyadic time to Q96. There is one
downward rounding in the first term and no rounding in the middle term. -/
namespace Psi094.Rotate
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12288

def dyad (a b : ℕ) : ℝ := (a:ℝ) / ((2^b:ℕ):ℝ)

lemma round_lg (lc tn ts : ℕ) :
    |(early lc tn ts:ℝ)/Q96R - ((lc:ℝ)/2^128/2) * dyad tn ts| ≤ 1/Q96R := by
  have h := abs_nat_shiftRight_sub_le (Nat.mul lc tn) (Nat.add ts 33)
  have he : ((Nat.mul lc tn:ℕ):ℝ) / ((2^Nat.add ts 33:ℕ):ℝ) / Q96R =
      ((lc:ℝ)/2^128/2) * dyad tn ts := by
    rw [nat_mul_eq,nat_add_eq,pow_add,dyad,Nat.cast_mul,Nat.cast_mul]
    norm_num [Q96R]
    ring
  rw [← he,← sub_div,abs_div,abs_of_pos Q96R_pos]
  exact div_le_div_of_nonneg_right h Q96R_pos.le

lemma log_time {lc lr tn ts : ℕ} {v : ℝ}
    (hv : |v - (lc:ℝ)/2^128| ≤ (lr:ℝ)/2^128)
    (hr : lr ≤ 2^30) (ht : tn ≤ 2^(ts+40)) :
    |(early lc tn ts:ℝ)/Q96R - v/2 * dyad tn ts| ≤ 2/Q48R := by
  have hd : 0 ≤ dyad tn ts := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hu : dyad tn ts ≤ 2^40 := by
    unfold dyad
    have hpos : (0:ℝ) < ((2^ts:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    rw [div_le_iff₀ hpos]
    rw [pow_add,mul_comm] at ht
    exact_mod_cast ht
  have hl : (lr:ℝ) / 2^128 ≤ 2^30/2^128 := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast hr) (by positivity)
  have hh := mul_le_mul (hv.trans hl) hu hd ((abs_nonneg _).trans (hv.trans hl))
  have he := abs_sub_le ((early lc tn ts:ℝ)/Q96R) ((lc:ℝ)/2^128/2 * dyad tn ts) (v/2 * dyad tn ts)
  rw [abs_sub_comm ((lc:ℝ)/2^128/2 * dyad tn ts),← sub_mul,← sub_div,abs_mul,abs_div,
    abs_of_nonneg hd,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  have h0 := round_lg lc tn ts
  norm_num [Q96R,Q48R,Q48] at hh he h0 ⊢
  linarith only [he,h0,hh]

lemma middle_exact {ts ds : ℕ} (hs : ts+ds ≤ 95) (hn dn a : ℕ) :
    (middle hn ts dn ds a:ℝ)/Q96R = (a:ℝ)*dyad hn ts*(dyad dn ds/2) := by
  have hp : (2:ℝ)^(95-(ts+ds)) * 2^ts * 2^ds = 2^95 := by
    rw [mul_assoc,← pow_add,← pow_add,Nat.sub_add_cancel hs]
  rw [middle,nat_shiftLeft_mul,nat_sub_eq,nat_add_eq,nat_mul_eq,nat_mul_eq,dyad,dyad]
  unfold Q96R
  push_cast
  field_simp
  linear_combination 2*(hn:ℝ)*dn*a * hp

#print axioms log_time
#print axioms middle_exact
end
end Psi094.Rotate
