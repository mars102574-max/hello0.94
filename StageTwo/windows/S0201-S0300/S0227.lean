import Direct300.Schedule

namespace Direct300.S0227

def slice : Slice := ⟨929020567, 932914698, 2633615695, 2645275963, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 243384 := by decide +kernel

def plan : Schedule 929020567 932914698 2633615695 2645275963 :=
  .leaf slice bounds.1

end Direct300.S0227
