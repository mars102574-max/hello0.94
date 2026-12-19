import Direct300.Schedule

namespace Direct300.S1629

def slice : Slice := ⟨6049207911, 6052745044, 18952261334, 18963906342, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221071 := by decide +kernel

def plan : Schedule 6049207911 6052745044 18952261334 18963906342 :=
  .leaf slice bounds.1

end Direct300.S1629
