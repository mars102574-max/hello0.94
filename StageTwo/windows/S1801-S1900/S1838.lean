import Direct300.Schedule

namespace Direct300.S1838

def slice : Slice := ⟨6786390893, 6789908477, 21386068305, 21397713313, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219849 := by decide +kernel

def plan : Schedule 6786390893 6789908477 21386068305 21397713313 :=
  .leaf slice bounds.1

end Direct300.S1838
