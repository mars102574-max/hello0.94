import Direct300.Schedule

namespace Direct300.S2288

def slice : Slice := ⟨8361149799, 8364632453, 26626322547, 26637967555, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217666 := by decide +kernel

def plan : Schedule 8361149799 8364632453 26626322547 26637967555 :=
  .leaf slice bounds.1

end Direct300.S2288
