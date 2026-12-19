import Direct300.Schedule

namespace Direct300.S4964

def slice : Slice := ⟨17500379576, 17503743659, 57787739184, 57799383134, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210256 := by decide +kernel

def plan : Schedule 17500379576 17503743659 57787739184 57799383134 :=
  .leaf slice bounds.1

end Direct300.S4964
