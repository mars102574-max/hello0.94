import Direct300.Schedule

namespace Direct300.S5892

def slice : Slice := ⟨20610248865, 20613587838, 68593324233, 68604968183, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208686 := by decide +kernel

def plan : Schedule 20610248865 20613587838 68593324233 68604968183 :=
  .leaf slice bounds.1

end Direct300.S5892
