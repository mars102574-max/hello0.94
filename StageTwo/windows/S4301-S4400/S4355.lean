import Direct300.Schedule

namespace Direct300.S4355

def slice : Slice := ⟨15445863022, 15449246840, 50696557037, 50708202047, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211489 := by decide +kernel

def plan : Schedule 15445863022 15449246840 50696557037 50708202047 :=
  .leaf slice bounds.1

end Direct300.S4355
