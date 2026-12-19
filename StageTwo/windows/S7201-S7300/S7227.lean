import Direct300.Schedule

namespace Direct300.S7227

def slice : Slice := ⟨25047410071, 25050719596, 84137996690, 84149640640, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206846 := by decide +kernel

def plan : Schedule 25047410071 25050719596 84137996690 84149640640 :=
  .leaf slice bounds.1

end Direct300.S7227
