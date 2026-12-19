import Direct300.Schedule

namespace Direct300.S6793

def slice : Slice := ⟨23609167456, 23612485856, 79084522650, 79096166597, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207400 := by decide +kernel

def plan : Schedule 23609167456 23612485856 79084522650 79096166597 :=
  .leaf slice bounds.1

end Direct300.S6793
