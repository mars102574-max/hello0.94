import Direct300.Schedule

namespace Direct300.S1461

def slice : Slice := ⟨5453494125, 5457049069, 16995899750, 17007544760, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222184 := by decide +kernel

def plan : Schedule 5453494125 5457049069 16995899750 17007544760 :=
  .leaf slice bounds.1

end Direct300.S1461
