import Direct300.Schedule

namespace Direct300.S5620

def slice : Slice := ⟨19701116074, 19704461934, 65426169996, 65437813942, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 209117 := by decide +kernel

def plan : Schedule 19701116074 19704461934 65426169996 65437813942 :=
  .leaf slice bounds.1

end Direct300.S5620
