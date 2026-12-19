import Direct300.Schedule

namespace Direct300.S2412

def slice : Slice := ⟨8792482497, 8795956835, 28070303716, 28081948728, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 217147 := by decide +kernel

def plan : Schedule 8792482497 8795956835 28070303716 28081948728 :=
  .leaf slice bounds.1

end Direct300.S2412
