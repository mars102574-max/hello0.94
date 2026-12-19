import Direct300.Schedule

namespace Direct300.S4005

def slice : Slice := ⟨14259357010, 14262753381, 46620803737, 46632448747, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212274 := by decide +kernel

def plan : Schedule 14259357010 14262753381 46620803737 46632448747 :=
  .leaf slice bounds.1

end Direct300.S4005
