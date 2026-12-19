import Direct300.Schedule

namespace Direct300.S4745

def slice : Slice := ⟨16762917421, 16766288176, 55237714265, 55249358213, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210673 := by decide +kernel

def plan : Schedule 16762917421 16766288176 55237714265 55249358213 :=
  .leaf slice bounds.1

end Direct300.S4745
