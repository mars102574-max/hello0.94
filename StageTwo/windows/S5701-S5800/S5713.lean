import Direct300.Schedule

namespace Direct300.S5713

def slice : Slice := ⟨20012170627, 20015514093, 66509057289, 66520701238, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208967 := by decide +kernel

def plan : Schedule 20012170627 20015514093 66509057289 66520701238 :=
  .leaf slice bounds.1

end Direct300.S5713
