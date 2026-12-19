import Direct300.Schedule

namespace Direct300.S0234

def slice : Slice := ⟨956261487, 960149658, 2715237560, 2726897827, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 243011 := by decide +kernel

def plan : Schedule 956261487 960149658 2715237560 2726897827 :=
  .leaf slice bounds.1

end Direct300.S0234
