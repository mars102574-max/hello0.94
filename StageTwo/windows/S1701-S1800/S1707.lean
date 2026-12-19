import Direct300.Schedule

namespace Direct300.S1707

def slice : Slice := ⟨6324809197, 6328338730, 19860572071, 19872217078, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 220596 := by decide +kernel

def plan : Schedule 6324809197 6328338730 19860572071 19872217078 :=
  .leaf slice bounds.1

end Direct300.S1707
