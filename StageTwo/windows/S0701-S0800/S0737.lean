import Direct300.Schedule

namespace Direct300.S0737

def slice : Slice := ⟨2844689917, 2848356769, 8570872116, 8582504085, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 229179 := by decide +kernel

def plan : Schedule 2844689917 2848356769 8570872116 8582504085 :=
  .leaf slice bounds.1

end Direct300.S0737
