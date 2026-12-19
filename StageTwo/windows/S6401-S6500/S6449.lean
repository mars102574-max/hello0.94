import Direct300.Schedule

namespace Direct300.S6449

def slice : Slice := ⟨22466358696, 22469684581, 75079004053, 75090648002, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207868 := by decide +kernel

def plan : Schedule 22466358696 22469684581 75079004053 75090648002 :=
  .leaf slice bounds.1

end Direct300.S6449
