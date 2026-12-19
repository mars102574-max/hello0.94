import Direct300.Schedule

namespace Direct300.S4648

def slice : Slice := ⟨16435804630, 16439178448, 54108251174, 54119895122, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210864 := by decide +kernel

def plan : Schedule 16435804630 16439178448 54108251174 54119895122 :=
  .leaf slice bounds.1

end Direct300.S4648
