import Direct300.Schedule

namespace Direct300.S0983

def slice : Slice := ⟨3740334352, 3743951558, 11432336642, 11443968611, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226076 := by decide +kernel

def plan : Schedule 3740334352 3743951558 11432336642 11443968611 :=
  .leaf slice bounds.1

end Direct300.S0983
