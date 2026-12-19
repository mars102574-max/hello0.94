import Direct300.Schedule

namespace Direct300.S2812

def slice : Slice := ⟨10177304328, 10180754706, 32728307488, 32739952497, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215649 := by decide +kernel

def plan : Schedule 10177304328 10180754706 32728307488 32739952497 :=
  .leaf slice bounds.1

end Direct300.S2812
