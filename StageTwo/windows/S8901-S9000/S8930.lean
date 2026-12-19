import Direct300.Schedule

namespace Direct300.S8930

def slice : Slice := ⟨30657042589, 30660322134, 103967642529, 103979286478, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204972 := by decide +kernel

def plan : Schedule 30657042589 30660322134 103967642529 103979286478 :=
  .leaf slice bounds.1

end Direct300.S8930
