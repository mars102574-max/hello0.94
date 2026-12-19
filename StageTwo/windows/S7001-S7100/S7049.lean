import Direct300.Schedule

namespace Direct300.S7049

def slice : Slice := ⟨24457996764, 24461309857, 82065373695, 82077017644, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207069 := by decide +kernel

def plan : Schedule 24457996764 24461309857 82065373695 82077017644 :=
  .leaf slice bounds.1

end Direct300.S7049
