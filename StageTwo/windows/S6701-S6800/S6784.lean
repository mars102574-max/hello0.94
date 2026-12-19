import Direct300.Schedule

namespace Direct300.S6784

def slice : Slice := ⟨23579300897, 23582619488, 78979727103, 78991371051, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207412 := by decide +kernel

def plan : Schedule 23579300897 23582619488 78979727103 78991371051 :=
  .leaf slice bounds.1

end Direct300.S6784
