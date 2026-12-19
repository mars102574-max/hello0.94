import Direct300.Schedule

namespace Direct300.S6794

def slice : Slice := ⟨23612485856, 23615804236, 79096166597, 79107810547, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207399 := by decide +kernel

def plan : Schedule 23612485856 23615804236 79096166597 79107810547 :=
  .leaf slice bounds.1

end Direct300.S6794
