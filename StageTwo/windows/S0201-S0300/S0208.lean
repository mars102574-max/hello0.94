import Direct300.Schedule

namespace Direct300.S0208

def slice : Slice := ⟨854862157, 858773543, 2412070636, 2423730903, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 244462 := by decide +kernel

def plan : Schedule 854862157 858773543 2412070636 2423730903 :=
  .leaf slice bounds.1

end Direct300.S0208
