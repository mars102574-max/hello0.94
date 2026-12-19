import Direct300.Schedule

namespace Direct300.S4609

def slice : Slice := ⟨16304200733, 16307575802, 53654137145, 53665781092, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210942 := by decide +kernel

def plan : Schedule 16304200733 16307575802 53654137145 53665781092 :=
  .leaf slice bounds.1

end Direct300.S4609
