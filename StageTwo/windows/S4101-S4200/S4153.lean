import Direct300.Schedule

namespace Direct300.S4153

def slice : Slice := ⟨14761616824, 14765007747, 48344265130, 48355910140, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211933 := by decide +kernel

def plan : Schedule 14761616824 14765007747 48344265130 48355910140 :=
  .leaf slice bounds.1

end Direct300.S4153
