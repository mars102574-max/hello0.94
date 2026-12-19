import Direct300.Schedule

namespace Direct300.S6795

def slice : Slice := ⟨23615804236, 23619122594, 79107810547, 79119454495, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207398 := by decide +kernel

def plan : Schedule 23615804236 23619122594 79107810547 79119454495 :=
  .leaf slice bounds.1

end Direct300.S6795
