import Direct300.Schedule

namespace Direct300.S6577

def slice : Slice := ⟨22891891334, 22895214385, 76569429575, 76581073526, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207691 := by decide +kernel

def plan : Schedule 22891891334 22895214385 76569429575 76581073526 :=
  .leaf slice bounds.1

end Direct300.S6577
