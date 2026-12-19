import Direct300.Schedule

namespace Direct300.S2271

def slice : Slice := ⟨8301934088, 8305417920, 26428357387, 26440002395, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217740 := by decide +kernel

def plan : Schedule 8301934088 8305417920 26428357387 26440002395 :=
  .leaf slice bounds.1

end Direct300.S2271
