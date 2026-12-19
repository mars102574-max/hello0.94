import Direct300.Schedule

namespace Direct300.S1289

def slice : Slice := ⟨4840292504, 4843868163, 14992958128, 15004603137, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223479 := by decide +kernel

def plan : Schedule 4840292504 4843868163 14992958128 15004603137 :=
  .leaf slice bounds.1

end Direct300.S1289
