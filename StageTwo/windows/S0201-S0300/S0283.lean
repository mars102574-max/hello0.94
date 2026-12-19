import Direct300.Schedule

namespace Direct300.S0283

def slice : Slice := ⟨1145864792, 1149716064, 3286590608, 3298250875, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 240705 := by decide +kernel

def plan : Schedule 1145864792 1149716064 3286590608 3298250875 :=
  .leaf slice bounds.1

end Direct300.S0283
