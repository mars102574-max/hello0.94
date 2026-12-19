import Direct300.Schedule

namespace Direct300.S6904

def slice : Slice := ⟨23977381536, 23980697610, 80377001030, 80388644982, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207255 := by decide +kernel

def plan : Schedule 23977381536 23980697610 80377001030 80388644982 :=
  .leaf slice bounds.1

end Direct300.S6904
