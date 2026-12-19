import Direct300.Schedule

namespace Direct300.S6235

def slice : Slice := ⟨21754098161, 21757428923, 72587198880, 72598842827, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208173 := by decide +kernel

def plan : Schedule 21754098161 21757428923 72587198880 72598842827 :=
  .leaf slice bounds.1

end Direct300.S6235
