import Direct300.Schedule

namespace Direct300.S6080

def slice : Slice := ⟨21237546715, 21240881126, 70782386720, 70794030671, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208401 := by decide +kernel

def plan : Schedule 21237546715 21240881126 70782386720 70794030671 :=
  .leaf slice bounds.1

end Direct300.S6080
