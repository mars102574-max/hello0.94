import Direct300.Schedule

namespace Direct300.S1110

def slice : Slice := ⟨4198395740, 4201992392, 12909596783, 12921228755, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 224791 := by decide +kernel

def plan : Schedule 4198395740 4201992392 12909596783 12921228755 :=
  .leaf slice bounds.1

end Direct300.S1110
