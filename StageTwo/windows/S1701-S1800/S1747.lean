import Direct300.Schedule

namespace Direct300.S1747

def slice : Slice := ⟨6465917066, 6469442848, 20326372447, 20338017457, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220362 := by decide +kernel

def plan : Schedule 6465917066 6469442848 20326372447 20338017457 :=
  .leaf slice bounds.1

end Direct300.S1747
