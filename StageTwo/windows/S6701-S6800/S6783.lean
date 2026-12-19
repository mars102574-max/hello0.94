import Direct300.Schedule

namespace Direct300.S6783

def slice : Slice := ⟨23575982285, 23579300897, 78968083154, 78979727103, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207414 := by decide +kernel

def plan : Schedule 23575982285 23579300897 78968083154 78979727103 :=
  .leaf slice bounds.1

end Direct300.S6783
