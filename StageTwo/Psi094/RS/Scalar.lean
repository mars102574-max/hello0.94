import Psi094.RS.Interval
import Psi094.RS.Scale

/-! Certify a sign from an enclosure of the rotated main sum.
Neither the main sum enclosure nor the fractional coordinate is
trusted without the corresponding inequalities. -/
namespace Psi094.RS.Horner
open Real
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem sign {t : ℝ} {ν m e : ℕ} {a : ℤ} {neg : Bool}
    (ht : 16 ≤ t/(2*π)) (hf : ⌊Real.sqrt (t/(2*π))⌋₊ = ν)
    (hm : |(m:ℝ)/S - (Real.sqrt (t/(2*π))-ν)| ≤ 1/2^48)
    (ha : |(a:ℝ)/S - main ν t| ≤ (e:ℝ)/S)
    (hc : accepts ν m a e neg = true) :
    if neg then Zeta.hardyZ t < 0 else 0 < Zeta.hardyZ t := by
  apply strict _ hc
  rw [margin_eq,reduced_eq,add_comm ((e:ℝ)/S)]
  refine (abs_sub_le _ (value ν m t) _).trans (add_le_add (hardy ht hf hm) ?_)
  rw [value,sub_sub_sub_cancel_right,abs_sub_comm]
  exact ha

#print axioms sign
end Psi094.RS.Horner

