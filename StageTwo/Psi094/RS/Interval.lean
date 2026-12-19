import Psi094.RS.Approx
import Psi094.RS.Strong

/-! First-order Hardy Z with both corrections evaluated by integers.
Only the main sum is left as an analytic expression. -/
namespace Psi094.RS.Horner
open Real Zeta.RiemannSiegel
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

def err (ν m : ℕ) := 63/10 * (upper ν m)^5 + 4/10^13

def main (ν : ℕ) (t : ℝ) :=
  mainSumOfPhase (riemannSiegelThetaApproximant 2 0 t) t ν

def value (ν m : ℕ) (t : ℝ) := main ν t - (-1:ℝ)^ν * total ν m

variable {t : ℝ} {ν m : ℕ}

theorem floor_pos (ht : 16 ≤ t / (2*π)) (hf : ⌊Real.sqrt (t/(2*π))⌋₊ = ν) :
    4 ≤ ν := by
  rw [← hf]
  apply Nat.le_floor
  norm_num
  exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)

lemma controlled (ht : 16 ≤ t / (2*π))
    (hu : fac (Real.sqrt (t/(2*π))) ≤ upper ν m) :
    hardyZErrorBoundRS t ≤ 63/10 * (upper ν m)^5 := by
  let T := t / (2*π)
  let q := fac (Real.sqrt T)
  have hp : 0 < T := (by norm_num : (0:ℝ) < 16).trans_le ht
  have h5 : T^(-(5/4) : ℝ) = q^5 := by
    unfold q
    rw [fac_pow hp,← Real.rpow_mul_natCast hp.le]
    norm_num
  have h15 : T^(-(15/4) : ℝ) = q^15 := by
    unfold q
    rw [fac_pow hp,← Real.rpow_mul_natCast hp.le]
    norm_num
  have hh : 4 ≤ Real.sqrt T := (Real.le_sqrt (by norm_num) hp.le).mpr (by
    exact (show (4:ℝ)^2 ≤ 16 by norm_num).trans ht)
  have hq : 0 ≤ q ∧ q ≤ 1/2 := fac_bounds hh
  have hr : q^15 ≤ q^5 := pow_le_pow_of_le_one hq.1 (by linarith [hq.2]) (by decide)
  have he : q^5 ≤ (upper ν m)^5 := pow_le_pow_left₀ hq.1 hu _
  change 25/4*T^(-(5/4):ℝ) + 1/32*T^(-(15/4):ℝ) ≤ _
  rw [h5,h15]
  linarith only [hr,he,pow_nonneg hq.1 5]

theorem hardy (ht : 16 ≤ t/(2*π)) (hf : ⌊Real.sqrt (t/(2*π))⌋₊ = ν)
    (hm : |(m:ℝ)/S - (Real.sqrt (t/(2*π))-ν)| ≤ 1/2^48) :
    |Zeta.hardyZ t - value ν m t| ≤ err ν m := by
  let p := Real.sqrt (t/(2*π))-ν
  have hp : 0 < t/(2*π) := by linarith
  have h0 : 0 ≤ p := sub_nonneg.mpr (hf ▸ Nat.floor_le (Real.sqrt_nonneg _))
  have h1 : p ≤ 1 := by
    unfold p
    rw [← hf]
    linarith only [Nat.lt_floor_add_one (Real.sqrt (t/(2*π)))]
  have hv := (radius (floor_pos ht hf) h0 hm).1
  rw [show (ν:ℝ)+p=Real.sqrt (t/(2*π)) by unfold p;ring] at hv
  have ha := (abs_hardyZRemainderRS_le ht).trans (controlled ht hv)
  have hb := total_good (floor_pos ht hf) h0 h1 hm
  have he : hardyZApproximantRS t = main ν t - (-1:ℝ)^ν * exact ν p := by
    rw [as_full hp (rfl : p = Real.sqrt (t/(2*π)) - ν)]
    unfold hardyZApproximantRS main p
    rw [hf,mul_assoc]
  refine (abs_sub_le _ (hardyZApproximantRS t) _).trans (add_le_add ha ?_)
  rw [he,value,sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact hb

#print axioms floor_pos
#print axioms controlled
#print axioms hardy
end
end Psi094.RS.Horner

