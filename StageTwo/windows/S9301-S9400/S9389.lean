import Direct300.Schedule

namespace Direct300.S9389

def slice : Slice := ⟨32160730729, 32164003250, 109312215306, 109323859254, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204533 := by decide +kernel

def plan : Schedule 32160730729 32164003250 109312215306 109323859254 :=
  .leaf slice bounds.1

end Direct300.S9389
