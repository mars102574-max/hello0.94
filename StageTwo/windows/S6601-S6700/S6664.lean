import Direct300.Schedule

namespace Direct300.S6664

def slice : Slice := ⟨23180915158, 23184236316, 77582453176, 77594097125, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207573 := by decide +kernel

def plan : Schedule 23180915158 23184236316 77582453176 77594097125 :=
  .leaf slice bounds.1

end Direct300.S6664
