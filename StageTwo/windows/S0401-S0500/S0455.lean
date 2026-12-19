import Direct300.Schedule

namespace Direct300.S0455

def slice : Slice := ⟨1799510120, 1803263126, 5290656683, 5302288655, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 234563 := by decide +kernel

def plan : Schedule 1799510120 1803263126 5290656683 5302288655 :=
  .leaf slice bounds.1

end Direct300.S0455
