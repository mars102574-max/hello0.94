import Direct300.Schedule

namespace Direct300.S4766

def slice : Slice := ⟨16833696734, 16837066835, 55482237201, 55493881150, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210632 := by decide +kernel

def plan : Schedule 16833696734 16837066835 55482237201 55493881150 :=
  .leaf slice bounds.1

end Direct300.S4766
