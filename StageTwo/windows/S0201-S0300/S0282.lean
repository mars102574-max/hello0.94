import Direct300.Schedule

namespace Direct300.S0282

def slice : Slice := ⟨1142012840, 1145864792, 3274930341, 3286590608, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 240747 := by decide +kernel

def plan : Schedule 1142012840 1145864792 3274930341 3286590608 :=
  .leaf slice bounds.1

end Direct300.S0282
