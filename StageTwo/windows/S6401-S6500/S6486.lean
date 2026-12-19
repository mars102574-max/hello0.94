import Direct300.Schedule

namespace Direct300.S6486

def slice : Slice := ⟨22589401561, 22592726620, 75509830181, 75521474130, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207817 := by decide +kernel

def plan : Schedule 22589401561 22592726620 75509830181 75521474130 :=
  .leaf slice bounds.1

end Direct300.S6486
