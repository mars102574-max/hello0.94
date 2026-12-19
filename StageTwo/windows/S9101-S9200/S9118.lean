import Direct300.Schedule

namespace Direct300.S9118

def slice : Slice := ⟨31273322722, 31276599344, 106156705018, 106168348967, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204789 := by decide +kernel

def plan : Schedule 31273322722 31276599344 106156705018 106168348967 :=
  .leaf slice bounds.1

end Direct300.S9118
