import Direct300.Schedule

namespace Direct300.S9027

def slice : Slice := ⟨30975085532, 30978363560, 105097105621, 105108749568, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204877 := by decide +kernel

def plan : Schedule 30975085532 30978363560 105097105621 105108749568 :=
  .leaf slice bounds.1

end Direct300.S9027
