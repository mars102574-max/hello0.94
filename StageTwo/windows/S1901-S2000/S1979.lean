import Direct300.Schedule

namespace Direct300.S1979

def slice : Slice := ⟨7281528477, 7285034196, 23028014634, 23039659644, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219108 := by decide +kernel

def plan : Schedule 7281528477 7285034196 23028014634 23039659644 :=
  .leaf slice bounds.1

end Direct300.S1979
