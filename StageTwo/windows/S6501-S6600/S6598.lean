import Direct300.Schedule

namespace Direct300.S6598

def slice : Slice := ⟨22961670800, 22964993391, 76813952514, 76825596463, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207662 := by decide +kernel

def plan : Schedule 22961670800 22964993391 76813952514 76825596463 :=
  .leaf slice bounds.1

end Direct300.S6598
