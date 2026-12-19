import Direct300.Schedule

namespace Direct300.S5372

def slice : Slice := ⟨18870527144, 18873879608, 62538470543, 62550114491, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209529 := by decide +kernel

def plan : Schedule 18870527144 18873879608 62538470543 62550114491 :=
  .leaf slice bounds.1

end Direct300.S5372
