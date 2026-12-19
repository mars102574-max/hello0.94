import Direct300.Schedule

namespace Direct300.S9364

def slice : Slice := ⟨32078912854, 32082185748, 109021116571, 109032760520, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204556 := by decide +kernel

def plan : Schedule 32078912854 32082185748 109021116571 109032760520 :=
  .leaf slice bounds.1

end Direct300.S9364
