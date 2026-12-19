import Direct300.Schedule

namespace Direct300.S4352

def slice : Slice := ⟨15435711362, 15439095283, 50661622007, 50673267018, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211496 := by decide +kernel

def plan : Schedule 15435711362 15439095283 50661622007 50673267018 :=
  .leaf slice bounds.1

end Direct300.S4352
