import Direct300.Schedule

namespace Direct300.S7984

def slice : Slice := ⟨27547263255, 27550558599, 92952466389, 92964110338, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205959 := by decide +kernel

def plan : Schedule 27547263255 27550558599 92952466389 92964110338 :=
  .leaf slice bounds.1

end Direct300.S7984
