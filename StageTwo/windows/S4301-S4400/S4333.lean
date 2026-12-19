import Direct300.Schedule

namespace Direct300.S4333

def slice : Slice := ⟨15371410338, 15374794912, 50440366829, 50452011838, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211536 := by decide +kernel

def plan : Schedule 15371410338 15374794912 50440366829 50452011838 :=
  .leaf slice bounds.1

end Direct300.S4333
