import Direct300.Schedule

namespace Direct300.S6487

def slice : Slice := ⟨22592726620, 22596051657, 75521474130, 75533118079, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207815 := by decide +kernel

def plan : Schedule 22592726620 22596051657 75521474130 75533118079 :=
  .leaf slice bounds.1

end Direct300.S6487
