import Direct300.Schedule

namespace Direct300.S2447

def slice : Slice := ⟨8914045727, 8917517801, 28477879045, 28489524055, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217005 := by decide +kernel

def plan : Schedule 8914045727 8917517801 28477879045 28489524055 :=
  .leaf slice bounds.1

end Direct300.S2447
