import Direct300.Schedule

namespace Direct300.S7576

def slice : Slice := ⟨26201253354, 26204556150, 88201735031, 88213378980, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206425 := by decide +kernel

def plan : Schedule 26201253354 26204556150 88201735031 88213378980 :=
  .leaf slice bounds.1

end Direct300.S7576
