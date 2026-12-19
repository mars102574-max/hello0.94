import Direct300.Schedule

namespace Direct300.S9171

def slice : Slice := ⟨31446962543, 31450238352, 106773834335, 106785478283, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204739 := by decide +kernel

def plan : Schedule 31446962543 31450238352 106773834335 106785478283 :=
  .leaf slice bounds.1

end Direct300.S9171
