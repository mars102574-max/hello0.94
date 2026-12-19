import Direct300.Schedule

namespace Direct300.S4873

def slice : Slice := ⟨17194122729, 17197489545, 56728139787, 56739783737, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210426 := by decide +kernel

def plan : Schedule 17194122729 17197489545 56728139787 56739783737 :=
  .leaf slice bounds.1

end Direct300.S4873
