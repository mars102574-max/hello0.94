import Direct300.Schedule

namespace Direct300.S6426

def slice : Slice := ⟨22389857159, 22393183559, 74811193217, 74822837164, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207900 := by decide +kernel

def plan : Schedule 22389857159 22393183559 74811193217 74822837164 :=
  .leaf slice bounds.1

end Direct300.S6426
