import Direct300.Schedule

namespace Direct300.S0439

def slice : Slice := ⟨1739406693, 1743166250, 5104545169, 5116177142, 11631973⟩

theorem bounds : slice.Valid ∧ slice.pages = 234973 := by decide +kernel

def plan : Schedule 1739406693 1743166250 5104545169 5116177142 :=
  .leaf slice bounds.1

end Direct300.S0439
