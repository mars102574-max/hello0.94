import Direct300.Schedule

namespace Direct300.S2927

def slice : Slice := ⟨10573741536, 10577185709, 34067483573, 34079128582, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215261 := by decide +kernel

def plan : Schedule 10573741536 10577185709 34067483573 34079128582 :=
  .leaf slice bounds.1

end Direct300.S2927
