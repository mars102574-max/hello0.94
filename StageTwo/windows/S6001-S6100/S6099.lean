import Direct300.Schedule

namespace Direct300.S6099

def slice : Slice := ⟨21300896438, 21304230395, 71003621761, 71015265708, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208373 := by decide +kernel

def plan : Schedule 21300896438 21304230395 71003621761 71015265708 :=
  .leaf slice bounds.1

end Direct300.S6099
