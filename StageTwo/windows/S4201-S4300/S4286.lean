import Direct300.Schedule

namespace Direct300.S4286

def slice : Slice := ⟨15212296315, 15215682519, 49893051384, 49904696394, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211638 := by decide +kernel

def plan : Schedule 15212296315 15215682519 49893051384 49904696394 :=
  .leaf slice bounds.1

end Direct300.S4286
