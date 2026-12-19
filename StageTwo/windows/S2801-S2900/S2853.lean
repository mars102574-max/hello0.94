import Direct300.Schedule

namespace Direct300.S2853

def slice : Slice := ⟨10318724849, 10322172984, 33205752873, 33217397883, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215509 := by decide +kernel

def plan : Schedule 10318724849 10322172984 33205752873 33217397883 :=
  .leaf slice bounds.1

end Direct300.S2853
