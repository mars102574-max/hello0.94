import Direct300.Schedule

namespace Direct300.S4020

def slice : Slice := ⟨14310298637, 14313694446, 46795478877, 46807123887, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212239 := by decide +kernel

def plan : Schedule 14310298637 14313694446 46795478877 46807123887 :=
  .leaf slice bounds.1

end Direct300.S4020
