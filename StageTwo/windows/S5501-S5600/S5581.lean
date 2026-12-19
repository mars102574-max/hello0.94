import Direct300.Schedule

namespace Direct300.S5581

def slice : Slice := ⟨19570607181, 19573954059, 64972055969, 64983699918, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209180 := by decide +kernel

def plan : Schedule 19570607181 19573954059 64972055969 64983699918 :=
  .leaf slice bounds.1

end Direct300.S5581
