import Direct300.Schedule

namespace Direct300.S7814

def slice : Slice := ⟨26986794691, 26990093088, 90972994992, 90984638938, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206150 := by decide +kernel

def plan : Schedule 26986794691 26990093088 90972994992 90984638938 :=
  .leaf slice bounds.1

end Direct300.S7814
