import Direct300.Schedule

namespace Direct300.S8527

def slice : Slice := ⟨29334084343, 29337370386, 99275130916, 99286774867, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205378 := by decide +kernel

def plan : Schedule 29334084343 29337370386 99275130916 99286774867 :=
  .leaf slice bounds.1

end Direct300.S8527
