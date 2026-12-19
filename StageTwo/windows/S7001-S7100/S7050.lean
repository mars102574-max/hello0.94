import Direct300.Schedule

namespace Direct300.S7050

def slice : Slice := ⟨24461309857, 24464622930, 82077017644, 82088661594, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207068 := by decide +kernel

def plan : Schedule 24461309857 24464622930 82077017644 82088661594 :=
  .leaf slice bounds.1

end Direct300.S7050
