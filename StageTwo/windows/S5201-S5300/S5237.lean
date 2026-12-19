import Direct300.Schedule

namespace Direct300.S5237

def slice : Slice := ⟨18417691639, 18421047838, 60966537373, 60978181321, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209763 := by decide +kernel

def plan : Schedule 18417691639 18421047838 60966537373 60978181321 :=
  .leaf slice bounds.1

end Direct300.S5237
