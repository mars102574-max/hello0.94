import Direct300.Schedule

namespace Direct300.S0984

def slice : Slice := ⟨3743951558, 3747568592, 11443968611, 11455600583, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 226065 := by decide +kernel

def plan : Schedule 3743951558 3747568592 11443968611 11455600583 :=
  .leaf slice bounds.1

end Direct300.S0984
