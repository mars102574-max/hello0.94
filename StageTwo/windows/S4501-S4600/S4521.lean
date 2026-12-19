import Direct300.Schedule

namespace Direct300.S4521

def slice : Slice := ⟨16007067541, 16010445476, 52629469597, 52641113546, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211121 := by decide +kernel

def plan : Schedule 16007067541 16010445476 52629469597 52641113546 :=
  .leaf slice bounds.1

end Direct300.S4521
