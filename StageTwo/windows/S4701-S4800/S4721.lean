import Direct300.Schedule

namespace Direct300.S4721

def slice : Slice := ⟨16682009909, 16685381416, 54958259477, 54969903428, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210720 := by decide +kernel

def plan : Schedule 16682009909 16685381416 54958259477 54969903428 :=
  .leaf slice bounds.1

end Direct300.S4721
