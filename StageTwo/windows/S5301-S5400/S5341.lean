import Direct300.Schedule

namespace Direct300.S5341

def slice : Slice := ⟨18766587188, 18769940501, 62177508110, 62189152060, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209583 := by decide +kernel

def plan : Schedule 18766587188 18769940501 62177508110 62189152060 :=
  .leaf slice bounds.1

end Direct300.S5341
