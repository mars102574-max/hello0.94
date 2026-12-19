import Direct300.Schedule

namespace Direct300.S4610

def slice : Slice := ⟨16307575802, 16310950840, 53665781092, 53677425046, 11643954⟩

theorem bounds : slice.Valid ∧ slice.pages = 210940 := by decide +kernel

def plan : Schedule 16307575802 16310950840 53665781092 53677425046 :=
  .leaf slice bounds.1

end Direct300.S4610
