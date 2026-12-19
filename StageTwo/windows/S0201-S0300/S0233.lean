import Direct300.Schedule

namespace Direct300.S0233

def slice : Slice := ⟨952372477, 956261487, 2703577293, 2715237560, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 243064 := by decide +kernel

def plan : Schedule 952372477 956261487 2703577293 2715237560 :=
  .leaf slice bounds.1

end Direct300.S0233
