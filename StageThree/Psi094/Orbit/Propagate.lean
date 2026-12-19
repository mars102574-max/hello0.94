import Psi094.Orbit.Prec

namespace Psi094.Orbit
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def cost (n : ℕ) : ℝ := 44*3^n - 23

theorem base_cost : cost 0 = 21 := by norm_num [cost]

theorem step_cost (n : ℕ) : cost (n+1) = 1 + (45 + 3*cost n) := by
  unfold cost
  rw [pow_succ]
  ring

theorem cost_limit {n : ℕ} (hn : n ≤ 13) : cost n ≤ 100000000 := by
  have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hn
  unfold cost
  norm_num at ht
  linarith

theorem propagate {n c u v : ℕ} {r x y z : ℝ} (hn : n ≤ 12)
    (hc : |n48Val c-r| ≤ 224/Q48R) (hr : |r| ≤ 1)
    (hu : Near (cost n) u x) (hv : Near (cost n) v y)
    (hx : |x| ≤ 1/12) (hz : |z| ≤ 1/12) (he : 2*r*x-y=z) :
    Safe c u v ∧ Near (cost (n+1)) (advance c u v) z := by
  have h1 := hu.small (cost_limit (by omega)) hx
  have h2 : |(n48Val c-r)*val u| ≤ 224/Q48R*(1/10) := by
    rw [abs_mul]
    exact mul_le_mul hc h1 (abs_nonneg _) (by have := Q48R_pos;positivity)
  have h3 : |r*(val u-x)| ≤ cost n/Q48R := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans (by rw [one_mul];exact hu)
  have h4 : |ideal c u v-z| ≤ (45+3*cost n)/Q48R := by
    have hd : ideal c u v-z = 2*((n48Val c-r)*val u) + 2*(r*(val u-x)) - (val v-y) := by
      rw [← he,ideal]
      ring
    rw [hd]
    unfold Near at hv
    have h5 := abs_le.mp h2
    have h6 := abs_le.mp h3
    have h7 := abs_le.mp hv
    norm_num [Q48R,Q48] at h5 h6 h7 ⊢
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have ht : |ideal c u v| ≤ 1 := by
    have hm := cost_limit (show n ≤ 13 by omega)
    norm_num [Q48R,Q48] at h4
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h4).1,(abs_le.mp hz).1],
      by linarith [(abs_le.mp h4).2,(abs_le.mp hz).2]⟩
  obtain ⟨hs,ha⟩ := safe_ideal ht
  rw [step_cost]
  exact ⟨hs,ha.bump h4⟩

#print axioms propagate
end
end Psi094.Orbit
