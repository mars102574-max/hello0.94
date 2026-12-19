import Direct300.Schedule

namespace Direct300.S6079

def slice : Slice := ⟨21234212281, 21237546715, 70770742771, 70782386720, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208403 := by decide +kernel

def plan : Schedule 21234212281 21237546715 70770742771 70782386720 :=
  .leaf slice bounds.1

end Direct300.S6079
