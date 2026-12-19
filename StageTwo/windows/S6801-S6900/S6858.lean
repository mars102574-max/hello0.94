import Direct300.Schedule

namespace Direct300.S6858

def slice : Slice := ⟨23824819648, 23828136681, 79841379357, 79853023307, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207315 := by decide +kernel

def plan : Schedule 23824819648 23828136681 79841379357 79853023307 :=
  .leaf slice bounds.1

end Direct300.S6858
