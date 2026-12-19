import Direct300.Schedule

namespace Direct300.S4439

def slice : Slice := ⟨15729964122, 15733344782, 51674665748, 51686309695, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211292 := by decide +kernel

def plan : Schedule 15729964122 15733344782 51674665748 51686309695 :=
  .leaf slice bounds.1

end Direct300.S4439
