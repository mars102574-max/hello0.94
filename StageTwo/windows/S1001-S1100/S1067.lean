import Direct300.Schedule

namespace Direct300.S1067

def slice : Slice := ⟨4043594275, 4047197585, 12409422093, 12421054062, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225207 := by decide +kernel

def plan : Schedule 4043594275 4047197585 12409422093 12421054062 :=
  .leaf slice bounds.1

end Direct300.S1067
