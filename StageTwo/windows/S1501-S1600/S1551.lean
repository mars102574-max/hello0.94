import Direct300.Schedule

namespace Direct300.S1551

def slice : Slice := ⟨5772998023, 5776543164, 18043950597, 18055595609, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 221572 := by decide +kernel

def plan : Schedule 5772998023 5776543164 18043950597 18055595609 :=
  .leaf slice bounds.1

end Direct300.S1551
