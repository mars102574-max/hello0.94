import Direct300.Schedule

namespace Direct300.S4071

def slice : Slice := ⟨14483437429, 14486831344, 47389374359, 47401019369, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212120 := by decide +kernel

def plan : Schedule 14483437429 14486831344 47389374359 47401019369 :=
  .leaf slice bounds.1

end Direct300.S4071
