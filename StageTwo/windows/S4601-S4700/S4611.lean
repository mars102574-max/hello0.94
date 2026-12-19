import Direct300.Schedule

namespace Direct300.S4611

def slice : Slice := ⟨16310950840, 16314325844, 53677425046, 53689068992, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 210938 := by decide +kernel

def plan : Schedule 16310950840 16314325844 53677425046 53689068992 :=
  .leaf slice bounds.1

end Direct300.S4611
