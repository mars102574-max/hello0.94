import Direct300.Schedule

namespace Direct300.S7292

def slice : Slice := ⟨25262488147, 25265796392, 84894853402, 84906497352, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206766 := by decide +kernel

def plan : Schedule 25262488147 25265796392 84894853402 84906497352 :=
  .leaf slice bounds.1

end Direct300.S7292
