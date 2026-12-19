import Direct300.Schedule

namespace Direct300.S2907

def slice : Slice := ⟨10504846961, 10508292194, 33834583382, 33846228392, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215328 := by decide +kernel

def plan : Schedule 10504846961 10508292194 33834583382 33846228392 :=
  .leaf slice bounds.1

end Direct300.S2907
