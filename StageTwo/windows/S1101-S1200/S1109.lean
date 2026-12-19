import Direct300.Schedule

namespace Direct300.S1109

def slice : Slice := ⟨4194798938, 4198395740, 12897964817, 12909596783, 11631966⟩

theorem bounds : slice.Valid ∧ slice.pages = 224801 := by decide +kernel

def plan : Schedule 4194798938 4198395740 12897964817 12909596783 :=
  .leaf slice bounds.1

end Direct300.S1109
