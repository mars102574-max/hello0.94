import Direct300.Schedule

namespace Direct300.S6184

def slice : Slice := ⟨21584198391, 21587530343, 71993357459, 72005001409, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208247 := by decide +kernel

def plan : Schedule 21584198391 21587530343 71993357459 72005001409 :=
  .leaf slice bounds.1

end Direct300.S6184
