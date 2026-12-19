import Direct300.Schedule

namespace Direct300.S7806

def slice : Slice := ⟨26960406854, 26963705398, 90879843394, 90891487346, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206159 := by decide +kernel

def plan : Schedule 26960406854 26963705398 90879843394 90891487346 :=
  .leaf slice bounds.1

end Direct300.S7806
