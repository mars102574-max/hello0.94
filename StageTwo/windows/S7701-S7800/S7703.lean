import Direct300.Schedule

namespace Direct300.S7703

def slice : Slice := ⟨26620558988, 26623859419, 89680516606, 89692160556, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206277 := by decide +kernel

def plan : Schedule 26620558988 26623859419 89680516606 89692160556 :=
  .leaf slice bounds.1

end Direct300.S7703
