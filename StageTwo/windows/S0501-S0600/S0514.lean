import Direct300.Schedule

namespace Direct300.S0514

def slice : Slice := ⟨2020280647, 2024011505, 5976942892, 5988574862, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 233179 := by decide +kernel

def plan : Schedule 2020280647 2024011505 5976942892 5988574862 :=
  .leaf slice bounds.1

end Direct300.S0514
