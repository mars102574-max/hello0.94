import Psi094.Profile.Data
import Psi094.Orbit.Samples

/-! The five short dyadic continuations share exactly the same model.
An overlap of seven nodes is sufficient for a central degree-seven
interpolant. The error applies to the entire sum at each retained node. -/
namespace Psi094.Profile
open Data Orbit Buthe.StageTwo.Opt.OSBridge Buthe.StageTwo.Opt.OSKernel
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem size : numerators.length = 3573 := by decide +kernel

theorem ranges : numerators.all (fun g => Nat.ble (14*2^81) g &&
    Nat.ble g (4096*2^81)) = true := by decide +kernel

theorem bounds {g : ℕ} (hg : g ∈ numerators) :
    14 ≤ freq (mode 0) g ∧ freq (mode 0) g ≤ 4096 := by
  have hh := List.all_eq_true.mp ranges g hg
  rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at hh
  rw [show freq (mode 0) g = g/(2:ℝ)^81 by norm_num [freq,mode]]
  exact ⟨(le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hh.1),
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hh.2)⟩

theorem valid {b : ℕ} (hb : b ≤ 7600) (g : ℕ) (hg : g ∈ numerators) :
    Model (mode b) g (tone (mode b) g) := by
  have ht : 14 ≤ freq (mode b) g ∧ freq (mode b) g ≤ 4096 := bounds hg
  apply tone_ok (by change 80+12 ≤ 95;decide) ht.1
  intro j hj
  have hj' : (j:ℝ) ≤ 180000 := by
    exact_mod_cast (show j ≤ 180000 by simp only [mode] at hj;omega)
  have hs : 0 ≤ time (mode b) j := by unfold time;positivity
  refine (mul_le_mul_of_nonneg_right ht.2 hs).trans ?_
  norm_num [time,mode]
  linarith

def estimate (w i : ℕ) := 2 * value 3573 (digit w i)
def exactSum (j : ℝ) := 2 * signal (mode 0) numerators j

theorem sample_error {b w i : ℕ} (hb : b ≤ 7600)
    (hw : rows (mode b) 10 numerators = w) (hi : i < 2048) :
    |estimate w i - exactSum (169757 + b + i)| ≤ 66/1000000 := by
  have ht := accurate (n:=10) (i:=i) (by decide) (valid hb) (by rw [size];decide) hi
  have he : left (mode b) 10 = 169757 + (b:ℝ) := by
    norm_num [left,right,mode];ring
  rw [size,hw,he] at ht
  rw [estimate,exactSum,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans
    (by norm_num [Orbit.cost,Q48R,Q48])

theorem moment_raw : (numerators.map fun g => g^7).sum ≤
    518 * (4096*2^81)^7 := by decide +kernel

#print axioms sample_error
#print axioms moment_raw
end
end Psi094.Profile
