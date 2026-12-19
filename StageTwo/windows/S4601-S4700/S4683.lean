import Direct300.Schedule

namespace Direct300.S4683

def slice : Slice := ⟨16553869318, 16557242023, 54515789400, 54527433349, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210795 := by decide +kernel

def plan : Schedule 16553869318 16557242023 54515789400 54527433349 :=
  .leaf slice bounds.1

end Direct300.S4683
