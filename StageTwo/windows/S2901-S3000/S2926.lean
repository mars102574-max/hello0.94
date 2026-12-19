import Direct300.Schedule

namespace Direct300.S2926

def slice : Slice := ⟨10570297310, 10573741536, 34055838562, 34067483573, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215265 := by decide +kernel

def plan : Schedule 10570297310 10573741536 34055838562 34067483573 :=
  .leaf slice bounds.1

end Direct300.S2926
