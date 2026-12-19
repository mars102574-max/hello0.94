import Direct300.Schedule

namespace Direct300.S1954

def slice : Slice := ⟨7193859107, 7197366862, 22736889397, 22748534409, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 219235 := by decide +kernel

def plan : Schedule 7193859107 7197366862 22736889397 22748534409 :=
  .leaf slice bounds.1

end Direct300.S1954
