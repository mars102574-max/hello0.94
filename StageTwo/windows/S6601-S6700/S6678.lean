import Direct300.Schedule

namespace Direct300.S6678

def slice : Slice := ⟨23227409406, 23230730262, 77745468466, 77757112416, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207554 := by decide +kernel

def plan : Schedule 23227409406 23230730262 77745468466 77757112416 :=
  .leaf slice bounds.1

end Direct300.S6678
