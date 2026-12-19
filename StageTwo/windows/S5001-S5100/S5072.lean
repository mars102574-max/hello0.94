import Direct300.Schedule

namespace Direct300.S5072

def slice : Slice := ⟨17863530072, 17866890981, 59045285719, 59056929668, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210057 := by decide +kernel

def plan : Schedule 17863530072 17866890981 59045285719 59056929668 :=
  .leaf slice bounds.1

end Direct300.S5072
