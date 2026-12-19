import Direct300.Schedule

namespace Direct300.S5299

def slice : Slice := ⟨18625723178, 18629077649, 61688462235, 61700106184, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209655 := by decide +kernel

def plan : Schedule 18625723178 18629077649 61688462235 61700106184 :=
  .leaf slice bounds.1

end Direct300.S5299
