import Direct300.Schedule

namespace Direct300.S0585

def slice : Slice := ⟨2284339136, 2288046766, 6802812733, 6814444705, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 231727 := by decide +kernel

def plan : Schedule 2284339136 2288046766 6802812733 6814444705 :=
  .leaf slice bounds.1

end Direct300.S0585
