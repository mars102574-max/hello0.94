import Direct300.Schedule

namespace Direct300.S1175

def slice : Slice := ⟨4431869283, 4435456385, 13665674812, 13677306781, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224194 := by decide +kernel

def plan : Schedule 4431869283 4435456385 13665674812 13677306781 :=
  .leaf slice bounds.1

end Direct300.S1175
