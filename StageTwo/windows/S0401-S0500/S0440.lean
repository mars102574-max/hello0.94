import Direct300.Schedule

namespace Direct300.S0440

def slice : Slice := ⟨1743166250, 1746925389, 5116177142, 5127809110, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 234947 := by decide +kernel

def plan : Schedule 1743166250 1746925389 5116177142 5127809110 :=
  .leaf slice bounds.1

end Direct300.S0440
