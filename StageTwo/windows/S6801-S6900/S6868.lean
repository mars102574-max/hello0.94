import Direct300.Schedule

namespace Direct300.S6868

def slice : Slice := ⟨23857989034, 23861305858, 79957818853, 79969462804, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207302 := by decide +kernel

def plan : Schedule 23857989034 23861305858 79957818853 79969462804 :=
  .leaf slice bounds.1

end Direct300.S6868
