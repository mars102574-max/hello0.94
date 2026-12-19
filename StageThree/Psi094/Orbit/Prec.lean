import Psi094.Orbit.Turn

/-! Fixed-point semantics. Samples and errors are measured on distinct
scales. In particular the input phase is biased by 2^60, while a stored
sample is biased by 2^48. -/
namespace Psi094.Orbit
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def val (z : ℕ) := (z:ℝ)/Q48R-1

def Near (e : ℝ) (z : ℕ) (x : ℝ) : Prop := |val z - x| ≤ e/Q48R

theorem floorQ {d a b : ℕ} {x : ℝ} (hd : 0 < d) (hx : -1 ≤ x)
    (he : (a:ℝ) - b = (x+1)*Q48R*d) :
    b ≤ a ∧ Near 1 ((a-b)/d) x := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht : 0 ≤ x+1 := by linarith
  have hq := Q48R_pos
  have hs : (b:ℝ) ≤ a := sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ (x+1)*Q48R*d))
  have hn : b ≤ a := by exact_mod_cast hs
  have hh := nat_div_real_bounds (a-b) d hd
  rw [Nat.cast_sub hn,he,mul_div_cancel_right₀ _ hp.ne'] at hh
  refine ⟨hn,abs_le.mpr ⟨?_,?_⟩⟩
  · unfold val
    field_simp
    linarith only [hh.2]
  · unfold val
    field_simp
    linarith only [hh.1]

theorem Near.bump {a b x y : ℝ} {z : ℕ} (h : Near a z x)
    (hh : |x-y| ≤ b/Q48R) : Near (a+b) z y := by
  have h' := abs_sub_le (val z) x y
  rw [Near,add_div]
  exact h'.trans (add_le_add h hh)

theorem Near.small {e x : ℝ} {z : ℕ} (h : Near e z x)
    (he : e ≤ 100000000) (hx : |x| ≤ 1/12) : |val z| ≤ 1/10 := by
  have hp := div_le_div_of_nonneg_right he Q48R_pos.le
  refine (abs_le.mpr ⟨?_,?_⟩) <;> norm_num [Near,Q48R,Q48] at h hp <;>
    linarith [(abs_le.mp h).1,(abs_le.mp h).2,(abs_le.mp hx).1,(abs_le.mp hx).2]

def ideal (c u v : ℕ) : ℝ := 2*n48Val c * val u - val v

theorem equation (c u v : ℕ) :
    (rise c 1 u:ℝ) - fall c 1 u v = (ideal c u v + 1)*Q48R*Q48R := by
  simp only [rise,fall,nat_add_eq,nat_mul_eq,ideal,n48Val,val,Q48R,B48R,B48_ONE,B48_2,B48,Q48]
  push_cast
  ring

theorem safe_ideal {c u v : ℕ} (h : |ideal c u v| ≤ 1) :
    Safe c u v ∧ Near 1 (advance c u v) (ideal c u v) := by
  obtain ⟨hl,hn⟩ := floorQ (by decide : 0 < Q48) (abs_le.mp h).1 (equation c u v)
  refine ⟨⟨hl,?_⟩,hn⟩
  have hu : (numerator c u v : ℝ) < 2^112 := by
    rw [numerator,Nat.cast_sub hl,equation]
    norm_num [Q48R,Q48]
    linarith only [(abs_le.mp h).2]
  exact_mod_cast hu

#print axioms safe_ideal
end
end Psi094.Orbit
