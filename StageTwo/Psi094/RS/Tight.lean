import Psi094.RS.AtLarge
import Psi094.RS.Dot

/-! A Q96 integer sign test for windows with at least 100 main terms.
The new multiplier is paid before the sign comparison. -/
namespace Psi094.RS.Horner.Tight
open Real Zeta.RiemannSiegel
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem hardy {t : ℝ} {ν m : ℕ} (hν : 100 ≤ ν) (ht : 16 ≤ t/(2*π)) (hf : ⌊Real.sqrt (t/(2*π))⌋₊ = ν)
    (hm : |(m:ℝ)/S - (Real.sqrt (t/(2*π))-ν)| ≤ 1/2^48) :
    |Zeta.hardyZ t - value ν m t| ≤ 21/25 * (upper ν m)^5 + 4/10^13 := by
  let p := Real.sqrt (t/(2*π))-ν
  have hp : 0 < t/(2*π) := by linarith
  have h0 : 0 ≤ p := sub_nonneg.mpr (hf ▸ Nat.floor_le (Real.sqrt_nonneg _))
  have h1 : p ≤ 1 := by
    unfold p
    rw [← hf]
    linarith only [Nat.lt_floor_add_one (Real.sqrt (t/(2*π)))]
  have hv := (radius (floor_pos ht hf) h0 hm).1
  rw [show (ν:ℝ)+p=Real.sqrt (t/(2*π)) by unfold p;ring] at hv
  have hT : 10000 ≤ t/(2*π) := by
    have hs : (100:ℝ) ≤ Real.sqrt (t/(2*π)) := by
      exact (show (100:ℝ) ≤ ν by exact_mod_cast hν).trans
        (hf ▸ Nat.floor_le (Real.sqrt_nonneg _))
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hs 2
    rw [Real.sq_sqrt hp.le] at h
    norm_num at h
    exact h
  have he' : (t/(2*π))^(-(5/4):ℝ) ≤ (upper ν m)^5 := by
    have h5 : (t/(2*π))^(-(5/4):ℝ) = fac (Real.sqrt (t/(2*π)))^5 := by
      rw [fac_pow hp,← Real.rpow_mul_natCast hp.le]
      norm_num
    rw [h5]
    exact pow_le_pow_left₀ (fac_bounds (Real.le_sqrt_of_sq_le (by linarith : (4:ℝ)^2 ≤ t/(2*π)))).1 hv 5
  have ha := (Narrow.sharper hT).trans (mul_le_mul_of_nonneg_left he' (by norm_num))
  have hb := total_good (floor_pos ht hf) h0 h1 hm
  have he : hardyZApproximantRS t = main ν t - (-1:ℝ)^ν * exact ν p := by
    rw [as_full hp (rfl : p = Real.sqrt (t/(2*π)) - ν)]
    unfold hardyZApproximantRS main p
    rw [hf,mul_assoc]
  refine (abs_sub_le _ (hardyZApproximantRS t) _).trans (add_le_add ha ?_)
  rw [he,value,sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact hb

end

def budget (ν m : ℕ) : ℕ := 84*10^40*(top ν m)^5 + 4*10^29*S^5

def margin (ν m e : ℕ) := e*unit + budget ν m

def accepts (ν m : ℕ) (a : ℤ) (e : ℕ) (neg : Bool) : Bool :=
  let x := reduced ν m a
  decide ((margin ν m e:ℤ) < (if neg then -x else x))

def safe (ν m : ℕ) (a : ℤ) (e : ℕ) (neg : Bool) : Bool :=
  Nat.ble 100 ν && accepts ν m a e neg

theorem budget_eq (ν m : ℕ) :
    (budget ν m:ℝ)/base = 21/25 * upper ν m^5 + 4/10^13 := by
  unfold budget base upper
  push_cast
  norm_num [S,D,den]
  ring

theorem margin_eq (ν m e : ℕ) :
    (margin ν m e:ℝ)/base = (e:ℝ)/S + (21/25 * upper ν m^5 + 4/10^13) := by
  rw [margin,Nat.cast_add,Nat.cast_mul,add_div,mul_div_assoc,unit_eq,budget_eq]
  ring

theorem strict {ν m e : ℕ} {a : ℤ} {neg : Bool} {z : ℝ}
    (h : |z-(reduced ν m a:ℝ)/base| ≤ (margin ν m e:ℝ)/base)
    (hc : accepts ν m a e neg = true) : if neg then z < 0 else 0 < z := by
  have he := abs_le.mp h
  cases neg
  · simp only [accepts,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] at hc
    have hl : (margin ν m e:ℝ) < (reduced ν m a:ℝ) := by exact_mod_cast hc
    have hh := div_lt_div_of_pos_right hl pos
    simp only [Bool.false_eq_true,↓reduceIte]
    linarith only [hh,he.1]
  · simp only [accepts,↓reduceIte,decide_eq_true_eq] at hc
    have hl : (margin ν m e:ℝ) < -(reduced ν m a:ℝ) := by exact_mod_cast hc
    have hh := div_lt_div_of_pos_right hl pos
    rw [neg_div] at hh
    simp only [↓reduceIte]
    linarith only [hh,he.2]

theorem sign {t : ℝ} {ν m e : ℕ} {a : ℤ} {neg : Bool}
    (ht : 16 ≤ t/(2*π)) (hf : ⌊Real.sqrt (t/(2*π))⌋₊ = ν)
    (hm : |(m:ℝ)/S - (Real.sqrt (t/(2*π))-ν)| ≤ 1/2^48)
    (ha : |(a:ℝ)/S - main ν t| ≤ (e:ℝ)/S)
    (hc : safe ν m a e neg = true) :
    if neg then Zeta.hardyZ t < 0 else 0 < Zeta.hardyZ t := by
  rw [safe,Bool.and_eq_true,Nat.ble_eq] at hc
  apply strict _ hc.2
  rw [margin_eq,reduced_eq,add_comm ((e:ℝ)/S)]
  refine (abs_sub_le _ (value ν m t) _).trans (add_le_add (hardy hc.1 ht hf hm) ?_)
  rw [value,sub_sub_sub_cancel_right,abs_sub_comm]
  exact ha

#print axioms hardy
#print axioms sign
end Psi094.RS.Horner.Tight
