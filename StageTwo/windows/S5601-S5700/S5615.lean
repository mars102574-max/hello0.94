import Direct300.Schedule

namespace Direct300.S5615

def slice : Slice := ⟨19684386379, 19687732370, 65367950246, 65379594196, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209125 := by decide +kernel

def plan : Schedule 19684386379 19687732370 65367950246 65379594196 :=
  .leaf slice bounds.1

end Direct300.S5615
