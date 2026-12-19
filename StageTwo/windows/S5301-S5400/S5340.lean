import Direct300.Schedule

namespace Direct300.S5340

def slice : Slice := ⟨18763233847, 18766587188, 62165864160, 62177508110, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209584 := by decide +kernel

def plan : Schedule 18763233847 18766587188 62165864160 62177508110 :=
  .leaf slice bounds.1

end Direct300.S5340
