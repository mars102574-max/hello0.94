import Direct300.Schedule

namespace Direct300.S1365

def slice : Slice := ⟨5111682421, 5115248576, 15877978847, 15889623856, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222885 := by decide +kernel

def plan : Schedule 5111682421 5115248576 15877978847 15889623856 :=
  .leaf slice bounds.1

end Direct300.S1365
