import Direct300.Schedule

namespace Direct300.S1133

def slice : Slice := ⟨4281080652, 4284673856, 13177132085, 13188764055, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224576 := by decide +kernel

def plan : Schedule 4281080652 4284673856 13177132085 13188764055 :=
  .leaf slice bounds.1

end Direct300.S1133
