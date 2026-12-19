import Direct300.Schedule

namespace Direct300.S1620

def slice : Slice := ⟨6017369205, 6020907240, 18847456250, 18859101258, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221128 := by decide +kernel

def plan : Schedule 6017369205 6020907240 18847456250 18859101258 :=
  .leaf slice bounds.1

end Direct300.S1620
