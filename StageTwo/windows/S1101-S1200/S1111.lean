import Direct300.Schedule

namespace Direct300.S1111

def slice : Slice := ⟨4201992392, 4205588891, 12921228755, 12932860723, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 224782 := by decide +kernel

def plan : Schedule 4201992392 4205588891 12921228755 12932860723 :=
  .leaf slice bounds.1

end Direct300.S1111
