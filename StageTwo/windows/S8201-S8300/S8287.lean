import Direct300.Schedule

namespace Direct300.S8287

def slice : Slice := ⟨28544951062, 28548241134, 96480583060, 96492227009, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205630 := by decide +kernel

def plan : Schedule 28544951062 28548241134 96480583060 96492227009 :=
  .leaf slice bounds.1

end Direct300.S8287
