import Direct300.Schedule

namespace Direct300.S6526

def slice : Slice := ⟨22722386623, 22725710796, 75975588156, 75987232106, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207761 := by decide +kernel

def plan : Schedule 22722386623 22725710796 75975588156 75987232106 :=
  .leaf slice bounds.1

end Direct300.S6526
