import Psi094.RS.Error

/-! The coefficient -2/(3π²) multiplies the signed third jet at
the normalized coordinate. -/
namespace Psi094.RS
open Real
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev num : ℕ := 67547455761558514
abbrev den : ℕ := 10^18
noncomputable def kp : ℝ := 2/(3*π^2)
noncomputable def kr : ℝ := (num:ℝ)/den

theorem distance : |kr - kp| ≤ 1/10^17 := by
  have hl : (314159265358979323846/10^20:ℝ) ≤ π := by linarith [Real.pi_gt_d20]
  have hu : π ≤ (314159265358979323847/10^20:ℝ) := by linarith [Real.pi_lt_d20]
  have hl' := pow_le_pow_left₀ (by norm_num) hl 2
  have hu' := pow_le_pow_left₀ (by positivity) hu 2
  have h : 0 < 3*π^2 := by positivity
  unfold kr kp
  rw [abs_le,le_sub_comm,sub_le_comm,div_le_iff₀ h,le_div_iff₀ h]
  norm_num [num,den]
  constructor <;> linarith only [hl',hu']

theorem small_kr : |kr| ≤ 68/1000 := by norm_num [kr,num,den]

theorem transfer {x y u : ℝ} (hy : |y| ≤ 1)
    (he : |x - y| ≤ 4/10^12) (hu : |u-y| ≤ 14/10^13) :
    |-(kr*u) - -(kp*x)| ≤ 4/10^13 := by
  have hx : |x| ≤ 2 := by
    have h := abs_sub_abs_le_abs_sub x y
    linarith
  have hv := abs_sub_le u y x
  rw [abs_sub_comm y x] at hv
  have ha : |u-x| ≤ 54/10^13 := by linarith
  rw [show -(kr*u) - -(kp*x) = kr*(x-u)+(kp-kr)*x by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_sub_comm x u,abs_sub_comm kp kr]
  exact (add_le_add (mul_le_mul small_kr ha (abs_nonneg _) (by norm_num))
    (mul_le_mul distance hx (abs_nonneg _) (by norm_num))).trans (by norm_num)

#print axioms distance
#print axioms transfer
end Psi094.RS

