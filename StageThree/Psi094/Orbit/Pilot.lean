import Psi094.Orbit.Total
import Psi094.Orbit.Samples

/-! 1517 dyadic ordinates, 8192 simultaneous times, aggregate error.
The identification with the closed zero list is separate. -/
namespace Psi094.Orbit.Pilot
open Data Buthe.StageTwo.Opt.OSBridge Buthe.StageTwo.Opt.OSKernel
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem size : numerators.length = 1517 := by decide +kernel

theorem ranges : numerators.all (fun g => Nat.ble (14*2^81) g &&
    Nat.ble g (2000*2^81)) = true := by decide +kernel

theorem valid (g : ℕ) (hg : g ∈ numerators) : Model low g (tone low g) := by
  have hh := List.all_eq_true.mp ranges g hg
  rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at hh
  exact low_ok hh.1 hh.2

def estimate (i : ℕ) := 2 * value 1517 (digit total i)
def exactSum (j : ℝ) := 2 * signal low numerators j

theorem sample_error {i : ℕ} (hi : i < 8192) :
    |estimate i - exactSum (84877 + i)| ≤ 253/1000000 := by
  have ht := accurate (n:=12) (i:=i) (by decide) valid (by rw [size];decide) hi
  rw [size,correct,show left low 12 = 84877 by norm_num [left,right,low]] at ht
  rw [estimate,exactSum,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans
    (by norm_num [cost,Q48R,Q48])

theorem moment_raw : (numerators.map fun g => g^7).sum ≤
    250 * (2000*2^81)^7 := by decide +kernel

#print axioms sample_error
#print axioms moment_raw
end
end Psi094.Orbit.Pilot
