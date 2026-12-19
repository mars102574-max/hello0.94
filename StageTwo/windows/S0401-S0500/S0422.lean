import Direct300.Schedule

namespace Direct300.S0422

def slice : Slice := ⟨1675429404, 1679196213, 4906801686, 4918433655, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 235426 := by decide +kernel

def plan : Schedule 1675429404 1679196213 4906801686 4918433655 :=
  .leaf slice bounds.1

end Direct300.S0422
