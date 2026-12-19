import Direct300.Schedule

namespace Direct300.S4287

def slice : Slice := ⟨15215682519, 15219068688, 49904696394, 49916341404, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211636 := by decide +kernel

def plan : Schedule 15215682519 15219068688 49904696394 49916341404 :=
  .leaf slice bounds.1

end Direct300.S4287
