import Direct300.Schedule

namespace Direct300.S6581

def slice : Slice := ⟨22905183405, 22908506368, 76616005374, 76627649324, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207686 := by decide +kernel

def plan : Schedule 22905183405 22908506368 76616005374 76627649324 :=
  .leaf slice bounds.1

end Direct300.S6581
