import Direct300.Schedule

namespace Direct300.S0399

def slice : Slice := ⟨1588642377, 1592428717, 4639181494, 4650841764, 11660270⟩

theorem bounds : slice.Valid ∧ slice.pages = 236647 := by decide +kernel

def plan : Schedule 1588642377 1592428717 4639181494 4650841764 :=
  .leaf slice bounds.1

end Direct300.S0399
