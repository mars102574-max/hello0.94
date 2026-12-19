import Direct300.Schedule

namespace Direct300.S7310

def slice : Slice := ⟨25322033561, 25325341454, 85104444490, 85116088440, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206744 := by decide +kernel

def plan : Schedule 25322033561 25325341454 85104444490 85116088440 :=
  .leaf slice bounds.1

end Direct300.S7310
