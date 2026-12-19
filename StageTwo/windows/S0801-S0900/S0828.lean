import Direct300.Schedule

namespace Direct300.S0828

def slice : Slice := ⟨3177443798, 3181090423, 9629381354, 9641013321, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 227915 := by decide +kernel

def plan : Schedule 3177443798 3181090423 9629381354 9641013321 :=
  .leaf slice bounds.1

end Direct300.S0828
