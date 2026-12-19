import Direct300.Schedule

namespace Direct300.S5534

def slice : Slice := ⟨19413274286, 19416622401, 64424790344, 64436434297, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 209258 := by decide +kernel

def plan : Schedule 19413274286 19416622401 64424790344 64436434297 :=
  .leaf slice bounds.1

end Direct300.S5534
