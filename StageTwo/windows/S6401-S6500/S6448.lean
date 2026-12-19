import Direct300.Schedule

namespace Direct300.S6448

def slice : Slice := ⟨22463032789, 22466358696, 75067360104, 75079004053, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207870 := by decide +kernel

def plan : Schedule 22463032789 22466358696 75067360104 75079004053 :=
  .leaf slice bounds.1

end Direct300.S6448
