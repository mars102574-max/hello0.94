import Direct300.Schedule

namespace Direct300.S6895

def slice : Slice := ⟨23947535942, 23950852203, 80272205485, 80283849436, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207267 := by decide +kernel

def plan : Schedule 23947535942 23950852203 80272205485 80283849436 :=
  .leaf slice bounds.1

end Direct300.S6895
