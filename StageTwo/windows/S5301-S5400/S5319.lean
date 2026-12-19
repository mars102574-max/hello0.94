import Direct300.Schedule

namespace Direct300.S5319

def slice : Slice := ⟨18692807346, 18696161265, 61921341223, 61932985174, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209620 := by decide +kernel

def plan : Schedule 18692807346 18696161265 61921341223 61932985174 :=
  .leaf slice bounds.1

end Direct300.S5319
