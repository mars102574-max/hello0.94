import Direct300.Schedule

namespace Direct300.S6110

def slice : Slice := ⟨21337568667, 21340902364, 71131705203, 71143349155, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208357 := by decide +kernel

def plan : Schedule 21337568667 21340902364 71131705203 71143349155 :=
  .leaf slice bounds.1

end Direct300.S6110
