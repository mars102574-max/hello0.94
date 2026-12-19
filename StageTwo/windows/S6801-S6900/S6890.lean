import Direct300.Schedule

namespace Direct300.S6890

def slice : Slice := ⟨23930954329, 23934270693, 80213985741, 80225629690, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207273 := by decide +kernel

def plan : Schedule 23930954329 23934270693 80213985741 80225629690 :=
  .leaf slice bounds.1

end Direct300.S6890
