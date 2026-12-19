import Direct300.Schedule

namespace Direct300.S1671

def slice : Slice := ⟨6197682229, 6201215222, 19441351728, 19452996738, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220813 := by decide +kernel

def plan : Schedule 6197682229 6201215222 19441351728 19452996738 :=
  .leaf slice bounds.1

end Direct300.S1671
