import Direct300.Schedule

namespace Direct300.S0179

def slice : Slice := ⟨741053523, 744990921, 2074099204, 2085747718, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 246088 := by decide +kernel

def plan : Schedule 741053523 744990921 2074099204 2085747718 :=
  .leaf slice bounds.1

end Direct300.S0179
