import Direct300.Schedule

namespace Direct300.S5668

def slice : Slice := ⟨19861688173, 19865032792, 65985079565, 65996723514, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209039 := by decide +kernel

def plan : Schedule 19861688173 19865032792 65985079565 65996723514 :=
  .leaf slice bounds.1

end Direct300.S5668
