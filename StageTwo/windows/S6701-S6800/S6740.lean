import Direct300.Schedule

namespace Direct300.S6740

def slice : Slice := ⟨23433261862, 23436581389, 78467393328, 78479037279, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207471 := by decide +kernel

def plan : Schedule 23433261862 23436581389 78467393328 78479037279 :=
  .leaf slice bounds.1

end Direct300.S6740
