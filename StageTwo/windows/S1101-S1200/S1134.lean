import Direct300.Schedule

namespace Direct300.S1134

def slice : Slice := ⟨4284673856, 4288266912, 13188764055, 13200396025, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224566 := by decide +kernel

def plan : Schedule 4284673856 4288266912 13188764055 13200396025 :=
  .leaf slice bounds.1

end Direct300.S1134
