import Direct300.Schedule

namespace Direct300.S4543

def slice : Slice := ⟨16081374526, 16084751739, 52885636486, 52897280434, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211076 := by decide +kernel

def plan : Schedule 16081374526 16084751739 52885636486 52897280434 :=
  .leaf slice bounds.1

end Direct300.S4543
