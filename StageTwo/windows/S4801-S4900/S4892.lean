import Direct300.Schedule

namespace Direct300.S4892

def slice : Slice := ⟨17258087051, 17261453291, 56949374828, 56961018774, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 210390 := by decide +kernel

def plan : Schedule 17258087051 17261453291 56949374828 56961018774 :=
  .leaf slice bounds.1

end Direct300.S4892
