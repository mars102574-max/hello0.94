import Direct300.Schedule

namespace Direct300.S5373

def slice : Slice := ⟨18873879608, 18877232045, 62550114491, 62561758441, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209528 := by decide +kernel

def plan : Schedule 18873879608 18877232045 62550114491 62561758441 :=
  .leaf slice bounds.1

end Direct300.S5373
