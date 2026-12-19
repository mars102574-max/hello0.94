import Direct300.Schedule

namespace Direct300.S5517

def slice : Slice := ⟨19356352296, 19359700860, 64226843205, 64238487154, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209286 := by decide +kernel

def plan : Schedule 19356352296 19359700860 64226843205 64238487154 :=
  .leaf slice bounds.1

end Direct300.S5517
