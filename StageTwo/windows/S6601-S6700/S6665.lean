import Direct300.Schedule

namespace Direct300.S6665

def slice : Slice := ⟨23184236316, 23187557452, 77594097125, 77605741073, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207571 := by decide +kernel

def plan : Schedule 23184236316 23187557452 77594097125 77605741073 :=
  .leaf slice bounds.1

end Direct300.S6665
