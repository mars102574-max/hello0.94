import Direct300.Schedule

namespace Direct300.S1080

def slice : Slice := ⟨4090425013, 4094026280, 12560637695, 12572269667, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 225080 := by decide +kernel

def plan : Schedule 4090425013 4094026280 12560637695 12572269667 :=
  .leaf slice bounds.1

end Direct300.S1080
