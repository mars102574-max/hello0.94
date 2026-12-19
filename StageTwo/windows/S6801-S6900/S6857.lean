import Direct300.Schedule

namespace Direct300.S6857

def slice : Slice := ⟨23821502595, 23824819648, 79829735410, 79841379357, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207316 := by decide +kernel

def plan : Schedule 23821502595 23824819648 79829735410 79841379357 :=
  .leaf slice bounds.1

end Direct300.S6857
