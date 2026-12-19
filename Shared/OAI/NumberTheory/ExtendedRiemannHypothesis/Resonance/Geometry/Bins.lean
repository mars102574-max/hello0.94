module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Basic

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

def slope (P : Plane) : ℝ := P 1 / P 0

namespace Params

variable {q : ℕ} (p : Params q)

@[no_expose]
def count : ℕ := ⌈2 * p.U / p.wf⌉₊

theorem count_eq : p.count = ⌈2 * p.U / p.wf⌉₊ := by unfold count; rfl

def mesh : ℝ := 2 * p.U / p.count

def fan : Fan p.count where
  x := !₂[1, 0]
  y := !₂[0, 1]
  cut i := -p.U + p.mesh * (i : ℝ)
  mono _ _ h := by
    have : 0 ≤ p.mesh := div_nonneg (mul_nonneg (by norm_num) p.U_pos.le) (Nat.cast_nonneg _)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) this)
  x_ne_zero := by
    intro h
    simpa using congrArg (fun P : Plane => P 0) h
  diff_ne r := by
    intro h
    simpa using congrArg (fun P : Plane => P 1) h

def Bin := Fan.Bin p.count

instance : Inhabited p.Bin := inferInstanceAs (Inhabited (Fan.Bin _))

instance : Fintype p.Bin := inferInstanceAs (Fintype (Fan.Bin _))

variable {p}

namespace Bin

variable (i : p.Bin)

def reg : Prop :=
  match i with
  | .mid _ => True
  | _ => False

def lo : ℝ :=
  match i with
  | .mid j => p.fan.cut j.castSucc
  | _ => 0

def hi : ℝ :=
  match i with
  | .mid j => p.fan.cut j.succ
  | _ => 0

def I : Set ℝ := Set.Icc i.lo i.hi

def sector : Set Plane := p.fan.inside i

def AcceptX : Prop := i.reg ∧ i.hi ≤ -p.g

def AcceptY : Prop := i.reg ∧ p.g ≤ i.lo

def Retain (x y w : p.Bin) (n : ℕ) : Prop :=
  x.AcceptX ∧ y.AcceptY ∧ w.reg ∧
    ∃ a ∈ x.I, ∃ b ∈ y.I, ∃ c ∈ w.I, |(b - c) / (b - a) - 1 / n| ≤ p.chi

end Bin
end Params
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
