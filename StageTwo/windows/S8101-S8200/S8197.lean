import Direct300.Schedule

namespace Direct300.S8197

def slice : Slice := ⟨28248774465, 28252066081, 95432627613, 95444271563, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205726 := by decide +kernel

def plan : Schedule 28248774465 28252066081 95432627613 95444271563 :=
  .leaf slice bounds.1

end Direct300.S8197
