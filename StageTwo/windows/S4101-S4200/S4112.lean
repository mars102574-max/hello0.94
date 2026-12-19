import Direct300.Schedule

namespace Direct300.S4112

def slice : Slice := ⟨14622557798, 14625950209, 47866819745, 47878464755, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212026 := by decide +kernel

def plan : Schedule 14622557798 14625950209 47866819745 47878464755 :=
  .leaf slice bounds.1

end Direct300.S4112
