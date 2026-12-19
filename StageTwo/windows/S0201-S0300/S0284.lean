import Direct300.Schedule

namespace Direct300.S0284

def slice : Slice := ⟨1149716064, 1153566657, 3298250875, 3309911139, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 240663 := by decide +kernel

def plan : Schedule 1149716064 1153566657 3298250875 3309911139 :=
  .leaf slice bounds.1

end Direct300.S0284
