import Psi094.Quarter.Analytic

/-! A pure Nat extension of correctionN48. The error bound is unchanged.
Use integer arithmetic near each quarter and the checked quotient elsewhere. -/
namespace Psi094.Quarter
open Zeta.RiemannSiegel
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
set_option autoImplicit false
set_option maxHeartbeats 500000

def close (u c : Nat) : Bool :=
  Nat.ble (Nat.mul u 1550) (Nat.add (Nat.mul c 1550) Q48) &&
  Nat.ble (Nat.mul c 1550) (Nat.add (Nat.mul u 1550) Q48)

abbrev left : Nat := 70368744177664
abbrev right : Nat := 211106232532992
abbrev offset : Nat := 134217728

def safe (y : Nat) : Option Nat :=
  let u := Nat.div y Q48
  if close u left then some (Nat.sub (Nat.add B48 (Nat.add right offset)) u)
  else if close u right then some (Nat.sub (Nat.add B48 (Nat.add u offset)) left)
  else correctionN48 y

theorem round {y : Nat} {p : ℝ} (he : |(y:ℝ) / Q96R - p| ≤ 1 / Q48R) :
    |((y / Q48 : Nat):ℝ) / Q48R - p| ≤ 2 / Q48R := by
  have hq : 0 < Q48 := by decide
  have hl : ((y / Q48 : Nat):ℝ) * Q48 ≤ y := by exact_mod_cast Nat.div_mul_le_self y Q48
  have hh : (y:ℝ) < ((y / Q48 : Nat):ℝ) * Q48 + Q48 := by
    have := Nat.mod_lt y hq
    have hy := Nat.mod_add_div y Q48
    rw [Nat.mul_comm Q48] at hy
    exact_mod_cast (show y < y / Q48 * Q48 + Q48 by omega)
  rcases abs_le.mp he with ⟨he₁,he₂⟩
  norm_num [Q48R,Q48,Q96R] at he₁ he₂ hl hh ⊢
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem close_spec {u c : Nat} {p : ℝ}
    (hu : |(u:ℝ) / Q48R - p| ≤ 2 / Q48R) (hc : close u c = true) :
    |p - (c:ℝ) / Q48R| ≤ 1/1540 := by
  simp only [close,Bool.and_eq_true,Nat.ble_eq,nat_mul_eq,nat_add_eq] at hc
  have h1 : (u:ℝ) * 1550 ≤ (c:ℝ) * 1550 + Q48 := by exact_mod_cast hc.1
  have h2 : (c:ℝ) * 1550 ≤ (u:ℝ) * 1550 + Q48 := by exact_mod_cast hc.2
  rcases abs_le.mp hu with ⟨hu₁,hu₂⟩
  norm_num [Q48R,Q48] at hu₁ hu₂ h1 h2 ⊢
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem safe_spec {y out : Nat} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (he : |(y:ℝ) / Q96R - p| ≤ 1 / Q48R) (h : safe y = some out) :
    |n48Val out - correction p| ≤ ((2^28 : Nat):ℝ) / Q48R := by
  let u := y / Q48
  have hu : |(u:ℝ) / Q48R - p| ≤ 2/Q48R := round he
  unfold safe at h
  change (if close u left then some (B48 + (right + offset) - u)
          else if close u right then some (B48 + (u + offset) - left)
          else correctionN48 y) = some out at h
  split at h
  · rename_i hc
    have hx : |p-1/4| ≤ 1/1540 := by
      rw [show (1:ℝ)/4 = (left:ℝ)/Q48R by norm_num [left,Q48R,Q48]]
      exact close_spec hu hc
    have hsub : u ≤ B48 + (right + offset) := by
      have hl := (abs_le.mp hu).2
      norm_num [Q48R,Q48] at hl
      have hv : (u:ℝ) ≤ 1000000000000000 := by linarith
      have hv' : u ≤ 1000000000000000 := by exact_mod_cast hv
      exact hv'.trans (by decide)
    rw [← Option.some.inj h,n48Val,Nat.cast_sub hsub]
    rcases abs_le.mp (near hx) with ⟨hl,hr⟩
    rcases abs_le.mp hu with ⟨hu₁,hu₂⟩
    norm_num [B48R,Q48R,B48,Q48,offset,right] at hu₁ hu₂ ⊢
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  split at h
  · rename_i hc
    have hx : |3/4-p| ≤ 1/1540 := by
      rw [abs_sub_comm,show (3:ℝ)/4 = (right:ℝ)/Q48R by norm_num [right,Q48R,Q48]]
      exact close_spec hu hc
    have hsub : left ≤ B48 + (u+offset) :=
      le_trans (by decide : left ≤ B48) (Nat.le_add_right _ _)
    rw [← Option.some.inj h,n48Val,Nat.cast_sub hsub]
    rcases abs_le.mp (far hx) with ⟨hl,hr⟩
    rcases abs_le.mp hu with ⟨hu₁,hu₂⟩
    norm_num [B48R,Q48R,B48,Q48,offset,left] at hu₁ hu₂ ⊢
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact correctionN48_spec h0 h1 he h

theorem hit_left : safe (2^94) = some (B48 + 2^47 + 2^27) := by decide +kernel
theorem hit_right : safe (3*2^94) = some (B48 + 2^47 + 2^27) := by decide +kernel
theorem missed_left : correctionN48 (2^94) = none := by decide +kernel
theorem missed_right : correctionN48 (3*2^94) = none := by decide +kernel

#print axioms safe_spec
end Psi094.Quarter
