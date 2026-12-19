import Direct300.Schedule

namespace Direct300.S8233

def slice : Slice := ⟨28367261784, 28370552781, 95851809790, 95863453743, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 205688 := by decide +kernel

def plan : Schedule 28367261784 28370552781 95851809790 95863453743 :=
  .leaf slice bounds.1

end Direct300.S8233
