import Direct300.Schedule

namespace Direct300.S0456

def slice : Slice := ⟨1803263126, 1807015730, 5302288655, 5313920623, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 234538 := by decide +kernel

def plan : Schedule 1803263126 1807015730 5302288655 5313920623 :=
  .leaf slice bounds.1

end Direct300.S0456
