import Psi094.Orbit.Window
import Psi094.Orbit.Anchor

/-! For a dyadic time lattice and dyadic ordinates, the phase argument
to the Q96 trigonometric kernel is exact. -/
namespace Psi094.Orbit
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

def freq (a : Mode) (g : ℕ) : ℝ := (g:ℝ)/(2*2^a.d)
def time (a : Mode) (t : ℝ) := t/2^a.k
def angle (a : Mode) (g : ℕ) (t : ℝ) := freq a g * time a t

def tone (a : Mode) (g : ℕ) (t : ℝ) :=
  amp (freq a g) (Real.cos (angle a g t)) (Real.sin (angle a g t))

theorem angle_value {a : Mode} {g j : ℕ} (hk : a.d+a.k ≤ 95) :
    ((Nat.shiftLeft (Nat.mul g j) (Nat.sub 95 (Nat.add a.d a.k)):ℕ):ℝ) / Q96R =
      angle a g j := by
  rw [nat_shiftLeft_mul,nat_mul_eq,nat_sub_eq,nat_add_eq]
  have h : (2:ℝ)^96 = 2^(95-(a.d+a.k)) * (2*2^a.d) * 2^a.k := by
    rw [mul_assoc _ (2*_),mul_assoc (2:ℝ),← pow_add,← pow_succ',← pow_add]
    congr 1
    omega
  unfold angle freq time Q96R
  push_cast
  rw [show (79228162514264337593543950336:ℝ) = 2^96 by norm_num,h]
  field_simp <;> ring

theorem ph_spec {a : Mode} {g j : ℕ} (hk : a.d+a.k ≤ 95) (hb : angle a g j ≤ 2^44) :
    |n48Val (ph a g j).re-Real.cos (angle a g j)| ≤ 224/Q48R ∧
    |n48Val (ph a g j).im-Real.sin (angle a g j)| ≤ 224/Q48R := by
  have hv := angle_value (g:=g) (j:=j) hk
  rw [← hv,div_le_iff₀ Q96R_pos] at hb
  rw [show (2:ℝ)^44*Q96R = 2^140 by norm_num [Q96R]] at hb
  have ht : Nat.shiftLeft (Nat.mul g j) (Nat.sub 95 (Nat.add a.d a.k)) ≤ 2^140 :=
    by exact_mod_cast hb
  rw [ph,← hv]
  exact cosSinPos48_spec ht

theorem seed_ok {a : Mode} {g j : ℕ} (hk : a.d+a.k ≤ 95) (hb : angle a g j ≤ 2^44)
    (hg : 14 ≤ freq a g) : Near 21 (seed a g j) (tone a g j) := by
  obtain ⟨hc,hs⟩ := ph_spec hk hb
  have he : ((Nat.shiftLeft 1 a.d:ℕ):ℝ) = 2^a.d := by
    rw [nat_shiftLeft_mul,one_mul];push_cast;rfl
  have hp : 0 < Nat.shiftLeft 1 a.d := by rw [nat_shiftLeft_mul];positivity
  unfold seed tone freq
  rw [← he]
  exact anchor_ok hp (by rw [he];exact hg) (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) hc hs

#print axioms seed_ok
end
end Psi094.Orbit
