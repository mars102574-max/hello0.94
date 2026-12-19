import Direct300.Schedule

namespace Direct300.S4992

def slice : Slice := ⟨17594562682, 17597925935, 58113769766, 58125413715, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210204 := by decide +kernel

def plan : Schedule 17594562682 17597925935 58113769766 58125413715 :=
  .leaf slice bounds.1

end Direct300.S4992
