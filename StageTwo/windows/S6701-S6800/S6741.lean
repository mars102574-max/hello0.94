import Direct300.Schedule

namespace Direct300.S6741

def slice : Slice := ⟨23436581389, 23439900894, 78479037279, 78490681227, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207470 := by decide +kernel

def plan : Schedule 23436581389 23439900894 78479037279 78490681227 :=
  .leaf slice bounds.1

end Direct300.S6741
