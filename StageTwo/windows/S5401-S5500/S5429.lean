import Direct300.Schedule

namespace Direct300.S5429

def slice : Slice := ⟨19061574217, 19064925135, 63202175657, 63213819607, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209433 := by decide +kernel

def plan : Schedule 19061574217 19064925135 63202175657 63213819607 :=
  .leaf slice bounds.1

end Direct300.S5429
