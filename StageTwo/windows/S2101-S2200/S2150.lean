import Direct300.Schedule

namespace Direct300.S2150

def slice : Slice := ⟨7879866414, 7883358922, 25019311246, 25030956257, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218282 := by decide +kernel

def plan : Schedule 7879866414 7883358922 25019311246 25030956257 :=
  .leaf slice bounds.1

end Direct300.S2150
