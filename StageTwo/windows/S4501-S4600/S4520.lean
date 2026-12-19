import Direct300.Schedule

namespace Direct300.S4520

def slice : Slice := ⟨16003689573, 16007067541, 52617825648, 52629469597, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211123 := by decide +kernel

def plan : Schedule 16003689573 16007067541 52617825648 52629469597 :=
  .leaf slice bounds.1

end Direct300.S4520
