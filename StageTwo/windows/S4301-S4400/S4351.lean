import Direct300.Schedule

namespace Direct300.S4351

def slice : Slice := ⟨15432327407, 15435711362, 50649976998, 50661622007, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211498 := by decide +kernel

def plan : Schedule 15432327407 15435711362 50649976998 50661622007 :=
  .leaf slice bounds.1

end Direct300.S4351
