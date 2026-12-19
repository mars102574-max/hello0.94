import Direct300.Schedule

namespace Direct300.S6488

def slice : Slice := ⟨22596051657, 22599376672, 75533118079, 75544762028, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207814 := by decide +kernel

def plan : Schedule 22596051657 22599376672 75533118079 75544762028 :=
  .leaf slice bounds.1

end Direct300.S6488
