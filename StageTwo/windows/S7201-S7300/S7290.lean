import Direct300.Schedule

namespace Direct300.S7290

def slice : Slice := ⟨25255871598, 25259179882, 84871565501, 84883209450, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206768 := by decide +kernel

def plan : Schedule 25255871598 25259179882 84871565501 84883209450 :=
  .leaf slice bounds.1

end Direct300.S7290
