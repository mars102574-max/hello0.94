import Direct300.Schedule

namespace Direct300.S2535

def slice : Slice := ⟨9219345757, 9222812293, 29502639875, 29514284887, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 216659 := by decide +kernel

def plan : Schedule 9219345757 9222812293 29502639875 29514284887 :=
  .leaf slice bounds.1

end Direct300.S2535
