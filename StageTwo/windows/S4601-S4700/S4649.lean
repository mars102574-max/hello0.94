import Direct300.Schedule

namespace Direct300.S4649

def slice : Slice := ⟨16439178448, 16442552234, 54119895122, 54131539070, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210862 := by decide +kernel

def plan : Schedule 16439178448 16442552234 54119895122 54131539070 :=
  .leaf slice bounds.1

end Direct300.S4649
