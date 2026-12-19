import Direct300.Schedule

namespace Direct300.S5532

def slice : Slice := ⟨19406577978, 19409926146, 64401502445, 64413146397, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209261 := by decide +kernel

def plan : Schedule 19406577978 19409926146 64401502445 64413146397 :=
  .leaf slice bounds.1

end Direct300.S5532
