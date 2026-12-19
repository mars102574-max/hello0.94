import Direct300.Schedule

namespace Direct300.S4340

def slice : Slice := ⟨15395101634, 15398485967, 50521881895, 50533526905, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211521 := by decide +kernel

def plan : Schedule 15395101634 15398485967 50521881895 50533526905 :=
  .leaf slice bounds.1

end Direct300.S4340
