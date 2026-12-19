import Direct300.Schedule

namespace Direct300.S9060

def slice : Slice := ⟨31083252281, 31086529798, 105481355950, 105492999899, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204845 := by decide +kernel

def plan : Schedule 31083252281 31086529798 105481355950 105492999899 :=
  .leaf slice bounds.1

end Direct300.S9060
