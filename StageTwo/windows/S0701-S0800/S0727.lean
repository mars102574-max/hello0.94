import Direct300.Schedule

namespace Direct300.S0727

def slice : Slice := ⟨2808008291, 2811677531, 8454552422, 8466184392, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 229328 := by decide +kernel

def plan : Schedule 2808008291 2811677531 8454552422 8466184392 :=
  .leaf slice bounds.1

end Direct300.S0727
