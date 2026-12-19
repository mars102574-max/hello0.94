import Direct300.Schedule

namespace Direct300.S6739

def slice : Slice := ⟨23429942314, 23433261862, 78455749379, 78467393328, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207472 := by decide +kernel

def plan : Schedule 23429942314 23433261862 78455749379 78467393328 :=
  .leaf slice bounds.1

end Direct300.S6739
