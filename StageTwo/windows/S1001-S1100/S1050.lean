import Direct300.Schedule

namespace Direct300.S1050

def slice : Slice := ⟨3982313650, 3985919673, 12211678608, 12223310577, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225377 := by decide +kernel

def plan : Schedule 3982313650 3985919673 12211678608 12223310577 :=
  .leaf slice bounds.1

end Direct300.S1050
