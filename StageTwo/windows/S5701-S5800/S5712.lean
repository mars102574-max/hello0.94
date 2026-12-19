import Direct300.Schedule

namespace Direct300.S5712

def slice : Slice := ⟨20008827136, 20012170627, 66497413340, 66509057289, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208969 := by decide +kernel

def plan : Schedule 20008827136 20012170627 66497413340 66509057289 :=
  .leaf slice bounds.1

end Direct300.S5712
