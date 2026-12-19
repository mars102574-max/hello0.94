import Direct300.Schedule

namespace Direct300.S6891

def slice : Slice := ⟨23934270693, 23937587037, 80225629690, 80237273640, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207272 := by decide +kernel

def plan : Schedule 23934270693 23937587037 80225629690 80237273640 :=
  .leaf slice bounds.1

end Direct300.S6891
