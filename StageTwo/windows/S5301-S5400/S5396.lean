import Direct300.Schedule

namespace Direct300.S5396

def slice : Slice := ⟨18950978766, 18954330577, 62817925329, 62829569277, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209489 := by decide +kernel

def plan : Schedule 18950978766 18954330577 62817925329 62829569277 :=
  .leaf slice bounds.1

end Direct300.S5396
