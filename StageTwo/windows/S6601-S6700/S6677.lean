import Direct300.Schedule

namespace Direct300.S6677

def slice : Slice := ⟨23224088528, 23227409406, 77733824515, 77745468466, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207555 := by decide +kernel

def plan : Schedule 23224088528 23227409406 77733824515 77745468466 :=
  .leaf slice bounds.1

end Direct300.S6677
