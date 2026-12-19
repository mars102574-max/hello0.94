import Direct300.Schedule

namespace Direct300.S1526

def slice : Slice := ⟨5684335037, 5687882837, 17752825363, 17764470373, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221738 := by decide +kernel

def plan : Schedule 5684335037 5687882837 17752825363 17764470373 :=
  .leaf slice bounds.1

end Direct300.S1526
