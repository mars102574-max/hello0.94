import Direct300.Schedule

namespace Direct300.S5099

def slice : Slice := ⟨17954264445, 17957624572, 59359672354, 59371316303, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210008 := by decide +kernel

def plan : Schedule 17954264445 17957624572 59359672354 59371316303 :=
  .leaf slice bounds.1

end Direct300.S5099
