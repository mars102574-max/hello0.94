import Direct300.Schedule

namespace Direct300.S4681

def slice : Slice := ⟨16547123813, 16550496581, 54492501502, 54504145451, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210798 := by decide +kernel

def plan : Schedule 16547123813 16550496581 54492501502 54504145451 :=
  .leaf slice bounds.1

end Direct300.S4681
