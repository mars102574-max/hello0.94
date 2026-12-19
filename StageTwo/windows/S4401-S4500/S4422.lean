import Direct300.Schedule

namespace Direct300.S4422

def slice : Slice := ⟨15672487747, 15675868980, 51476718606, 51488362556, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211328 := by decide +kernel

def plan : Schedule 15672487747 15675868980 51476718606 51488362556 :=
  .leaf slice bounds.1

end Direct300.S4422
