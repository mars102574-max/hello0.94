import Direct300.Schedule

namespace Direct300.S8163

def slice : Slice := ⟨28136849241, 28140141445, 95036733333, 95048377282, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205763 := by decide +kernel

def plan : Schedule 28136849241 28140141445 95036733333 95048377282 :=
  .leaf slice bounds.1

end Direct300.S8163
