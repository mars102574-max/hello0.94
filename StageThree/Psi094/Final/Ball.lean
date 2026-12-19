import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Psi094.Final.Eval
set_option autoImplicit false
set_option maxHeartbeats 900000

structure Ball where
  center : ℚ
  radius : ℚ

def Ball.Covers (b : Ball) (x : ℝ) : Prop := |(b.center:ℝ) - x| ≤ b.radius

def Ball.add (a b : Ball) : Ball := ⟨a.center + b.center, a.radius + b.radius⟩
def Ball.mul (a : Ball) (p : ℚ) : Ball := ⟨p*a.center, |p| * a.radius⟩

def D : ℕ := 2^192
def down (x : ℚ) : ℚ := (⌊x*D⌋:ℤ) / (D:ℚ)
def up (x : ℚ) : ℚ := (⌈x*D⌉:ℤ) / (D:ℚ)
def Ball.rounded (a : Ball) : Ball := ⟨down a.center, up a.radius + 1/D⟩

theorem down_le (x : ℚ) : down x ≤ x :=
  (div_le_iff₀ (by norm_num [D] : (0:ℚ) < D)).mpr (Int.floor_le _)

theorem le_up (x : ℚ) : x ≤ up x :=
  (le_div_iff₀ (by norm_num [D] : (0:ℚ) < D)).mpr (Int.le_ceil _)

theorem down_error (x : ℚ) : x ≤ down x + 1/D := by
  unfold down
  rw [← add_div]
  exact (le_div_iff₀ (by norm_num [D] : (0:ℚ) < D)).mpr (Int.lt_floor_add_one _).le

variable {a b : Ball} {x y : ℝ}

theorem Ball.Covers.add (h : a.Covers x) (k : b.Covers y) : (a.add b).Covers (x+y) := by
  unfold Covers Ball.add
  simp only [Rat.cast_add]
  rw [show (a.center:ℝ)+b.center-(x+y) = (a.center-x)+(b.center-y) by ring]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem Ball.Covers.mul (h : a.Covers x) (p : ℚ) : (a.mul p).Covers ((p:ℝ)*x) := by
  unfold Covers Ball.mul
  simp only [Rat.cast_mul, Rat.cast_abs, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem Ball.Covers.rounded (h : a.Covers x) : a.rounded.Covers x := by
  have l := (Rat.cast_le (K:=ℝ)).mpr (down_le a.center)
  have r := (Rat.cast_le (K:=ℝ)).mpr (down_error a.center)
  have u := (Rat.cast_le (K:=ℝ)).mpr (le_up a.radius)
  unfold Covers Ball.rounded
  push_cast at r ⊢
  have h' := abs_le.mp h
  have hp : (0:ℝ) ≤ 1/D := by positivity
  apply abs_le.mpr
  constructor <;> linarith only [h'.1,h'.2,l,r,u,hp]

def Ball.fits (a : Ball) (c r : ℚ) : Bool :=
  decide (|a.center-c| + a.radius ≤ r)

theorem Ball.Covers.fits {c r : ℚ} (h : a.Covers x) (ok : a.fits c r = true) :
    |x - c| ≤ (r:ℝ) := by
  have hr := (Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true ok : |a.center-c| + a.radius ≤ r)
  push_cast at hr
  unfold Covers at h
  rw [abs_sub_comm] at h
  rw [add_comm] at hr
  exact (abs_sub_le x a.center c).trans ((add_le_add h le_rfl).trans hr)

end Psi094.Final.Eval
