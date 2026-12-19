import Direct300.Schedule

namespace Direct300.S0622

def slice : Slice := ⟨2421322755, 2425019472, 7233195612, 7244827580, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 231045 := by decide +kernel

def plan : Schedule 2421322755 2425019472 7233195612 7244827580 :=
  .leaf slice bounds.1

end Direct300.S0622
